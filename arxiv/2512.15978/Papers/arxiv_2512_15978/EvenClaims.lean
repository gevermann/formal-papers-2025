module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasia Halfpap, "A note on the rainbow
   Turán number of brooms with length 2 handles", arXiv:2512.15978,
   https://arxiv.org/abs/2512.15978. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15978.Defs
public import PaperLib.Combinatorics.EdgeColoring.Factorization

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Even-Case Component Structure, Claims 1 & 2, and Construction 2.1

This module formalizes the even-$k$ structural analysis, maximum-degree lemma, Claim 1, the
nonexistence half of Claim 2, and the refutation of Construction 2.1 (including both the
$n$-vertex disjoint-copies construction and the explicit $k = 4$ counterexample in Figure 3) from
`arXiv:2512.15978`. All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_15978.hasRainbowFreeProperColoring_top_fin_k_broomGraph_two`,
  `Papers.arxiv_2512_15978.div_mul_k_le_rainbowExtremalNumber_of_even`: for even $k \ge 2$,
  $K_k$ admits a rainbow-$B_{k,2}$-free proper $(k - 1)$-edge-coloring, yielding the lower bound
  $\lfloor n / k \rfloor \cdot \binom{k}{2} \le \mathrm{ex}^*(n, B_{k,2})$.
- `Papers.arxiv_2512_15978.even_densest_component_isKEdgeColoring`,
  `Papers.arxiv_2512_15978.even_densest_component_card_and_edges`,
  `Papers.arxiv_2512_15978.two_mul_add_one_mul_edges_le_of_even`: for even $k \ge 4$, any
  connected rainbow-$B_{k,2}$-free component $H$ with $2|E(H)| > (k - 1)|V(H)|$ satisfies
  $|V(H)| = k + 1$, $|E(H)| = k^2 / 2$, and every rainbow-$B_{k,2}$-free proper edge-coloring of
  $H$ uses exactly $k$ colors; consequently every $n$-vertex rainbow-$B_{k,2}$-free graph obeys
  $2(k + 1)|E(G)| \le k^2 n$.
- `Papers.arxiv_2512_15978.exists_degree_eq_k_of_card_edges_eq_sq_div_two`: every subgraph $H$
  of $K_{k+1}$ with $k^2 / 2$ edges (for even $k$) contains a vertex of degree $k$ and has
  $\Delta(H) = k$.
- `Papers.arxiv_2512_15978.exists_rainbowCopy_broomGraph_two_iff_exists_degree_sub_one`:
  Claim 1: a properly $k$-edge-colored subgraph $H$ of $K_{k+1}$ with
  $k^2 / 2$ edges contains a rainbow copy of $B_{k,2}$ if and only if $H$ has a vertex of degree
  $k - 1$.
- `Papers.arxiv_2512_15978.isGoodSubgraph_iff_compl`,
  `Papers.arxiv_2512_15978.not_isGoodSubgraph_two`,
  `Papers.arxiv_2512_15978.not_isGoodSubgraph_four`: complement characterization of good
  subgraphs and the nonexistence half of Claim 2 showing that $K_3$
  and $K_5$ have no good subgraphs.
- `Papers.arxiv_2512_15978.IsJRComponent`,
  `Papers.arxiv_2512_15978.not_isRainbowFree_of_isJRComponent`,
  `Papers.arxiv_2512_15978.jrConstructionGraph`,
  `Papers.arxiv_2512_15978.jrConstructionColoring`,
  `Papers.arxiv_2512_15978.not_isRainbowFree_jrConstruction`,
  `Papers.arxiv_2512_15978.jrCounterexampleFour`,
  `jrCounterexampleFour_is_jr_and_has_rainbow_B42`: Construction 2.1, its $n$-vertex
  disjoint-copies graph and coloring, its failure
  for every even $k \ge 2$ and $n \ge k + 1$, and the explicit Figure 3 witness for $k = 4$.

## Source correspondence

- `main.tex`, lines 245–306, 318, and 332–365: Construction 2.1, Figure 3, even-$k$
  densest-component analysis,
  maximum-degree observation (line 340), Claim 1, and Claim 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_15978

open Finset SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Even $k$ $(k - 1)$-regular lower bound -/

section EvenLowerBound

/-- For every even $k \ge 2$, the complete graph $K_k$ admits a proper $(k - 1)$-edge-coloring
(via $1$-factorization of $K_k$), which has strictly fewer than $k = |E(B_{k,2})|$ colors and is
therefore rainbow-$B_{k,2}$-free. -/
theorem hasRainbowFreeProperColoring_top_fin_k_broomGraph_two {k : ℕ}
    (heven : Even k) (hk : 2 ≤ k) :
    HasRainbowFreeProperColoring (broomGraph k 2) (⊤ : SimpleGraph (Fin k)) := by
  rcases heven with ⟨r, hr⟩
  have hm : Fintype.card (Fin k) = 2 * (r - 1) + 2 := by
    rw [Fintype.card_fin]
    omega
  have hfac : (⊤ : SimpleGraph (Fin k)).IsKFactorable 1 (2 * (r - 1) + 1) :=
    isKFactorable_top_of_card_eq_two_mul_add_two hm
  refine hasRainbowFreeProperColoring_of_colorable_lineGraph_lt hfac.colorable_lineGraph ?_
  rw [ncard_edgeSet_broomGraph]
  omega

/-- Taking $\lfloor n / k \rfloor$ disjoint copies of $K_k$ together with $n \bmod k$ isolated
vertices gives $\lfloor n / k \rfloor \cdot \frac{k(k - 1)}{2} \le \mathrm{ex}^*(n, B_{k,2})$ for
every even $k \ge 2$. -/
theorem div_mul_k_le_rainbowExtremalNumber_of_even {k : ℕ}
    (heven : Even k) (hk : 2 ≤ k) (n : ℕ) :
    (n / k) * (k * (k - 1) / 2) ≤ rainbowExtremalNumber n (broomGraph k 2) := by
  have h := div_mul_card_edgeFinset_le_rainbowExtremalNumber
    (U := Fin k) (H := (⊤ : SimpleGraph (Fin k)))
    (broomGraph_connected k 2)
    (hasRainbowFreeProperColoring_top_fin_k_broomGraph_two heven hk) n
  rw [Fintype.card_fin, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.choose_two_right] at h
  exact h

end EvenLowerBound

/-! ### 2. Matching bounds for color classes and densest-component analysis -/

section EvenDensestComponent

private def edgeColor {V α : Type*} {G : SimpleGraph V} (c : G.EdgeLabeling α) :
    G.edgeSet → α :=
  c

private theorem colorClass_card_le_half {U α : Type*} [Fintype U] [DecidableEq α]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c) (a : α) :
    2 * #(Finset.univ.filter fun e : H.edgeSet ↦ edgeColor c e = a) ≤ Fintype.card U := by
  let E : Finset H.edgeSet := Finset.univ.filter fun e : H.edgeSet ↦ edgeColor c e = a
  classical
  let S : Finset (Sym2 U) := E.image Subtype.val
  have hS_card : #S = #E := Finset.card_image_of_injective E Subtype.val_injective
  have hpair : (S : Set (Sym2 U)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 he₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 he₂
    change Disjoint (x₁ : Sym2 U).toFinset (x₂ : Sym2 U).toFinset
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hadj : H.lineGraph.Adj x₁ x₂ := lineGraph_adj_iff_exists.2
      ⟨fun h ↦ hne (congrArg Subtype.val h), v, Sym2.mem_toFinset.1 hv₁, Sym2.mem_toFinset.1 hv₂⟩
    exact (isProperEdgeColoring_iff.1 hprop) hadj
      ((Finset.mem_filter.1 hx₁).2.trans (Finset.mem_filter.1 hx₂).2.symm)
  have hcard_two : ∀ e ∈ S, #e.toFinset = 2 := by
    intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
    exact Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet x.2)
  have hbi : #(S.biUnion Sym2.toFinset) = 2 * #E := by
    rw [Finset.card_biUnion hpair, Finset.sum_congr rfl hcard_two, Finset.sum_const, smul_eq_mul,
      mul_comm, hS_card]
  have hle : #(S.biUnion Sym2.toFinset) ≤ Fintype.card U := by
    simpa [Finset.card_univ] using Finset.card_le_univ (S.biUnion Sym2.toFinset)
  change 2 * #E ≤ Fintype.card U
  omega

private theorem card_edgeFinset_le_ncard_range_mul_half {U α : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c) :
    #H.edgeFinset ≤ (Set.range (edgeColor c)).ncard * (Fintype.card U / 2) := by
  classical
  have hfin : (Set.range (edgeColor c)).Finite := Set.finite_range (edgeColor c)
  let C : Finset α := hfin.toFinset
  have hC_card : #C = (Set.range (edgeColor c)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  have hfib : #H.edgeFinset =
      ∑ a ∈ C, #(Finset.univ.filter fun e : H.edgeSet ↦ edgeColor c e = a) := by
    rw [← card_edgeSet, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun e _ ↦ by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨e, rfl⟩)
  rw [hfib, ← hC_card]
  calc
    ∑ a ∈ C, #(Finset.univ.filter fun e : H.edgeSet ↦ edgeColor c e = a)
      ≤ ∑ _a ∈ C, (Fintype.card U / 2) :=
        Finset.sum_le_sum fun a _ ↦ by have := colorClass_card_le_half hprop a; omega
    _ = #C * (Fintype.card U / 2) := by rw [Finset.sum_const, smul_eq_mul]

private theorem colorClass_card_eq_of_sum_eq {U α : Type*} [Fintype U] [DecidableEq α]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c)
    {r : ℕ} (hr : Fintype.card U / 2 = r)
    {C : Finset α} (hC : ∀ e : H.edgeSet, edgeColor c e ∈ C)
    (hedges : #H.edgeFinset = #C * r) :
    ∀ a ∈ C, #(Finset.univ.filter fun e : H.edgeSet ↦ edgeColor c e = a) = r := by
  have hsum : ∑ a ∈ C, #(Finset.univ.filter fun e : H.edgeSet ↦ edgeColor c e = a) =
      ∑ _a ∈ C, r := by
    have h1 : #H.edgeFinset =
        ∑ a ∈ C, #(Finset.univ.filter fun e : H.edgeSet ↦ edgeColor c e = a) := by
      rw [← card_edgeSet, ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun e _ ↦ Finset.mem_coe.2 (hC e)
    rw [← h1, hedges, Finset.sum_const, smul_eq_mul]
  have hle : ∀ a ∈ C,
      #(Finset.univ.filter fun e : H.edgeSet ↦ edgeColor c e = a) ≤ r := fun a _ ↦ by
    have := colorClass_card_le_half hprop a
    omega
  intro a ha
  by_contra hne
  have hstrict := Finset.sum_lt_sum hle ⟨a, ha, lt_of_le_of_ne (hle a ha) hne⟩
  omega

private lemma even_sq_div_two_mul_two {r : ℕ} : 2 * ((r + r) ^ 2 / 2) = 4 * (r * r) := by
  have : (r + r) ^ 2 = 2 * (2 * (r * r)) := by ring
  omega

private lemma even_pred_mul_succ {r : ℕ} (hr : 1 ≤ r) :
    (r + r - 1) * (r + r + 1) + 1 = 4 * (r * r) := by
  have h1 : 1 ≤ r + r := by omega
  zify [h1]
  ring

private theorem exists_vertex_ge_degree_of_mul_lt {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {d : ℕ}
    (hd : d * Fintype.card U < 2 * #H.edgeFinset) :
    ∃ v : U, d + 1 ≤ H.degree v := by
  by_contra h
  push Not at h
  have hle : ∑ v : U, H.degree v ≤ ∑ _v : U, d :=
    Finset.sum_le_sum fun v _ ↦ Nat.lt_succ_iff.1 (h v)
  rw [sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm (Fintype.card U) d] at hle
  omega

private theorem exists_bristle_subset_ne_color {U α : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c)
    {v : U} {R : Finset U} (hR : R ⊆ H.neighborFinset v) (a : α) {m : ℕ} (hm : m + 1 ≤ #R) :
    ∃ S ⊆ R, #S = m ∧ ∀ z ∈ S, (hz : H.Adj v z) → c.get v z hz ≠ a := by
  classical
  let A := R.filter fun z ↦ ∃ hz : H.Adj v z, c.get v z hz ≠ a
  let B := R.filter fun z ↦ ¬ ∃ hz : H.Adj v z, c.get v z hz ≠ a
  have hB_le : #B ≤ 1 := by
    refine Finset.card_le_one.2 fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have hz₁' := Finset.mem_filter.1 hz₁
    have hz₂' := Finset.mem_filter.1 hz₂
    have hadj₁ : H.Adj v z₁ := (H.mem_neighborFinset v z₁).1 (hR hz₁'.1)
    have hadj₂ : H.Adj v z₂ := (H.mem_neighborFinset v z₂).1 (hR hz₂'.1)
    have hc₁ : c.get v z₁ hadj₁ = a := by by_contra hne; exact hz₁'.2 ⟨hadj₁, hne⟩
    have hc₂ : c.get v z₂ hadj₂ = a := by by_contra hne; exact hz₂'.2 ⟨hadj₂, hne⟩
    exact (isProperEdgeColoring_iff_forall_adj.1 hprop) v z₁ z₂ hadj₁ hadj₂ (hc₁.trans hc₂.symm)
  have hpart := Finset.card_filter_add_card_filter_not (s := R)
    (p := fun z ↦ ∃ hz : H.Adj v z, c.get v z hz ≠ a)
  change #A + #B = #R at hpart
  obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq (by omega : m ≤ #A)
  exact ⟨S, hSA.trans (Finset.filter_subset _ _), hS_card,
    fun z hzS _ ↦ (Finset.mem_filter.1 (hSA hzS)).2.choose_spec⟩

private theorem no_adj_to_nonneighbor_of_degree_ge {U α : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c)
    {k : ℕ} (hk : 2 ≤ k) (hrf : IsRainbowFree (broomGraph k 2) H c)
    {v u w : U} (hv : k ≤ H.degree v) (hvu : H.Adj v u) (huw : H.Adj u w) (hwv : w ≠ v) :
    H.Adj v w := by
  classical
  by_contra hnot
  have hcard : k - 2 + 1 ≤ #((H.neighborFinset v).erase u) := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v u).2 hvu), card_neighborFinset_eq_degree]
    omega
  obtain ⟨S, hSR, hS_card, hcol_ne⟩ := exists_bristle_subset_ne_color hprop
    (Finset.erase_subset u _) (c.get w u huw.symm) hcard
  have hS_adj : ∀ z ∈ S, H.Adj v z := fun z hz ↦
    (H.mem_neighborFinset v z).1 (Finset.mem_of_mem_erase (hSR hz))
  obtain ⟨f, hf⟩ := exists_rainbowCopy_broomGraph_two_of_handle_bristles hprop hk hwv huw.symm
    hvu.symm S hS_card hS_adj (fun hwS ↦ hnot (hS_adj w hwS))
    (fun huS ↦ (Finset.mem_erase.1 (hSR huS)).1 rfl) hcol_ne
  exact hrf f hf

private theorem no_adj_neighbors_of_degree_gt {U α : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c)
    {k : ℕ} (hk : 2 ≤ k) (hrf : IsRainbowFree (broomGraph k 2) H c)
    {v u w : U} (hv : k + 1 ≤ H.degree v) (hvu : H.Adj v u) (hvw : H.Adj v w) (huw : H.Adj u w) :
    False := by
  classical
  have hcard : k - 2 + 1 ≤ #(((H.neighborFinset v).erase u).erase w) := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huw.ne', (H.mem_neighborFinset v w).2 hvw⟩),
      Finset.card_erase_of_mem ((H.mem_neighborFinset v u).2 hvu), card_neighborFinset_eq_degree]
    omega
  obtain ⟨S, hSR, hS_card, hcol_ne⟩ := exists_bristle_subset_ne_color hprop
    ((Finset.erase_subset w _).trans (Finset.erase_subset u _)) (c.get w u huw.symm) hcard
  have hS_adj : ∀ z ∈ S, H.Adj v z := fun z hz ↦
    (H.mem_neighborFinset v z).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hSR hz)))
  obtain ⟨f, hf⟩ := exists_rainbowCopy_broomGraph_two_of_handle_bristles hprop hk hvw.ne' huw.symm
    hvu.symm S hS_card hS_adj (fun hwS ↦ (Finset.mem_erase.1 (hSR hwS)).1 rfl)
    (fun huS ↦ (Finset.mem_erase.1 (Finset.mem_of_mem_erase (hSR huS))).1 rfl) hcol_ne
  exact hrf f hf

private theorem adj_v_of_ne_of_degree_ge {U α : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    (hconn : H.Connected) {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c)
    {k : ℕ} (hk : 2 ≤ k) (hrf : IsRainbowFree (broomGraph k 2) H c)
    {v : U} (hv : k ≤ H.degree v) :
    ∀ x : U, x ≠ v → H.Adj v x := by
  have hstep : ∀ {a b : U} (p : H.Walk a b), (a = v ∨ H.Adj v a) → b ≠ v → H.Adj v b := by
    intro a b p
    induction p with
    | nil =>
      rintro (rfl | hva) hne
      · exact False.elim (hne rfl)
      · exact hva
    | @cons x y z hxy q ih =>
      rintro (rfl | hvx) hz
      · exact ih (Or.inr hxy) hz
      · by_cases hyv : y = v
        · exact ih (Or.inl hyv) hz
        · exact ih (Or.inr (no_adj_to_nonneighbor_of_degree_ge hprop hk hrf hv hvx hxy hyv)) hz
  intro x hx
  exact hstep (hconn v x).some (Or.inl rfl) hx

private theorem degree_eq_k_of_dense_connected {U α : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    (hconn : H.Connected) {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c)
    {k : ℕ} (hk : 3 ≤ k) (hrf : IsRainbowFree (broomGraph k 2) H c)
    (hdense : (k - 1) * Fintype.card U < 2 * #H.edgeFinset)
    {v : U} (hv : k ≤ H.degree v) :
    H.degree v = k := by
  classical
  by_contra hne
  have hgt : k + 1 ≤ H.degree v := by omega
  have hall : ∀ x : U, x ≠ v → H.Adj v x :=
    adj_v_of_ne_of_degree_ge hconn hprop (by omega) hrf hv
  have hdeg_other : ∀ x : U, x ≠ v → H.degree x = 1 := by
    intro x hx
    have hns : H.neighborFinset x = {v} := by
      ext y
      rw [mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hxy
        by_contra hyv
        exact no_adj_neighbors_of_degree_gt hprop (by omega) hrf hgt
          (hall x hx) (hall y hyv) hxy
      · rintro rfl
        exact (hall x hx).symm
    rw [← card_neighborFinset_eq_degree, hns, Finset.card_singleton]
  have hdeg_v : H.degree v = Fintype.card U - 1 := by
    have hns : H.neighborFinset v = Finset.univ.erase v := by
      ext x
      rw [mem_neighborFinset, Finset.mem_erase, and_iff_left (Finset.mem_univ x)]
      exact ⟨fun h ↦ h.ne', hall x⟩
    rw [← card_neighborFinset_eq_degree, hns, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  have hsum : ∑ x : U, H.degree x = 2 * (Fintype.card U - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hdeg_v]
    have hrest : ∑ x ∈ Finset.univ.erase v, H.degree x = Fintype.card U - 1 := by
      rw [Finset.sum_congr rfl (fun x hx ↦ hdeg_other x (Finset.mem_erase.1 hx).1),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        smul_eq_mul, mul_one]
    omega
  rw [sum_degrees_eq_twice_card_edges] at hsum
  have hbound : 2 * (Fintype.card U - 1) ≤ (k - 1) * Fintype.card U := by
    have h2 : 2 ≤ k - 1 := by omega
    calc
      2 * (Fintype.card U - 1) ≤ 2 * Fintype.card U := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
      _ ≤ (k - 1) * Fintype.card U := Nat.mul_le_mul_right _ h2
  omega

/-- Densest-component structure with an explicit coloring for even $k \ge 4$ (`main.tex`,
lines 333–337): if a connected graph $H$ carries a rainbow-$B_{k,2}$-free proper edge-coloring
$c$ and satisfies $2 |E(H)| > (k - 1) |V(H)|$, then $|V(H)| = k + 1$, $|E(H)| = k^2 / 2$, and
$c$ uses exactly $k$ colors. -/
theorem even_densest_component_isKEdgeColoring {U α : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    {k : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (hconn : H.Connected)
    {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c)
    (hrf : IsRainbowFree (broomGraph k 2) H c)
    (hdense : (k - 1) * Fintype.card U < 2 * #H.edgeFinset) :
    Fintype.card U = k + 1 ∧ #H.edgeFinset = k ^ 2 / 2 ∧ IsKEdgeColoring H k c := by
  classical
  obtain ⟨v, hv⟩ := exists_vertex_ge_degree_of_mul_lt (d := k - 1) hdense
  have hvk : k ≤ H.degree v := by omega
  have hdeg_v : H.degree v = k :=
    degree_eq_k_of_dense_connected hconn hprop (by omega) hrf hdense hvk
  have hall : ∀ x : U, x ≠ v → H.Adj v x :=
    adj_v_of_ne_of_degree_ge hconn hprop (by omega) hrf hvk
  have hns_v : H.neighborFinset v = Finset.univ.erase v := by
    ext x
    rw [mem_neighborFinset, Finset.mem_erase, and_iff_left (Finset.mem_univ x)]
    exact ⟨fun h ↦ h.ne', hall x⟩
  have hcard_U : Fintype.card U = k + 1 := by
    have h1 : #((Finset.univ : Finset U).erase v) = k := by
      rw [← hns_v, card_neighborFinset_eq_degree, hdeg_v]
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h1
    have hpos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.2 ⟨v⟩
    omega
  let vColors : Finset α := (H.neighborFinset v).attach.image fun z ↦
    c.get v z.1 ((H.mem_neighborFinset v z.1).1 z.2)
  have hvColors_card : #vColors = k := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, card_neighborFinset_eq_degree, hdeg_v]
    · intro z₁ z₂ heq
      exact Subtype.ext ((isProperEdgeColoring_iff_forall_adj.1 hprop) v z₁.1 z₂.1
        ((H.mem_neighborFinset v z₁.1).1 z₁.2) ((H.mem_neighborFinset v z₂.1).1 z₂.2) heq)
  have hrange_eq : Set.range (edgeColor c) = (vColors : Set α) := by
    ext a
    rw [Set.mem_range, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      revert he
      refine Sym2.ind (fun u w huw ↦ ?_) e
      by_cases huv : u = v
      · subst huv
        refine ⟨⟨w, (H.mem_neighborFinset u w).2 huw⟩, Finset.mem_attach _ _, rfl⟩
      · by_cases hwv : w = v
        · subst hwv
          refine ⟨⟨u, (H.mem_neighborFinset w u).2 huw.symm⟩, Finset.mem_attach _ _, ?_⟩
          exact congrArg (edgeColor c) (Subtype.ext Sym2.eq_swap)
        · by_contra hnot_inc
          have hvu : H.Adj v u := hall u huv
          have hvw : H.Adj v w := hall w hwv
          let S : Finset U := ((H.neighborFinset v).erase u).erase w
          have hS_card : #S = k - 2 := by
            have hu_mem : u ∈ H.neighborFinset v := (H.mem_neighborFinset v u).2 hvu
            have hw_mem : w ∈ (H.neighborFinset v).erase u :=
              Finset.mem_erase.2 ⟨huw.ne', (H.mem_neighborFinset v w).2 hvw⟩
            rw [Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem hu_mem,
              card_neighborFinset_eq_degree, hdeg_v]
            omega
          have hS_adj : ∀ z ∈ S, H.Adj v z := fun z hz ↦
            (H.mem_neighborFinset v z).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
          have hw_not : w ∉ S := fun h ↦ (Finset.mem_erase.1 h).1 rfl
          have hu_not : u ∉ S := fun h ↦
            (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
          have hcol_ne : ∀ z ∈ S, (hz : H.Adj v z) → c.get v z hz ≠ c.get w u huw.symm := by
            intro z hzS hz hc_eq
            apply hnot_inc
            refine ⟨⟨z, (H.mem_neighborFinset v z).2 hz⟩, Finset.mem_attach _ _, ?_⟩
            exact hc_eq.trans (congrArg (edgeColor c) (Subtype.ext Sym2.eq_swap))
          obtain ⟨f, hf⟩ := exists_rainbowCopy_broomGraph_two_of_handle_bristles
            hprop (by omega) hwv huw.symm hvu.symm S hS_card hS_adj hw_not hu_not hcol_ne
          exact hrf f hf
    · rintro ⟨⟨z, hz⟩, _, rfl⟩
      exact ⟨⟨s(v, z), (H.mem_neighborFinset v z).1 hz⟩, rfl⟩
  have hncard : (Set.range (edgeColor c)).ncard = k := by
    rw [hrange_eq, Set.ncard_coe_finset, hvColors_card]
  have hkcol : IsKEdgeColoring H k c :=
    isKEdgeColoring_iff.2 ⟨Set.finite_range (edgeColor c), hncard⟩
  have hle : #H.edgeFinset ≤ k ^ 2 / 2 := by
    have h1 := card_edgeFinset_le_ncard_range_mul_half hprop
    rw [hncard, hcard_U] at h1
    rcases heven with ⟨r, rfl⟩
    have h2 : (r + r + 1) / 2 = r := by omega
    have h3 : (r + r) * r = (r + r) ^ 2 / 2 := by
      have : (r + r) ^ 2 = 2 * ((r + r) * r) := by ring
      omega
    rw [h2, h3] at h1
    exact h1
  have hge : k ^ 2 / 2 ≤ #H.edgeFinset := by
    rw [hcard_U] at hdense
    rcases heven with ⟨r, rfl⟩
    have h1 := even_pred_mul_succ (r := r) (by omega)
    have h2 := even_sq_div_two_mul_two (r := r)
    omega
  exact ⟨hcard_U, le_antisymm hle hge, hkcol⟩

/-- Densest-component order and edge count for even $k \ge 4$ (`main.tex`, lines 333–337): if a
connected graph $H$ admits a rainbow-$B_{k,2}$-free proper edge-coloring and satisfies
$2 |E(H)| > (k - 1) |V(H)|$, then $|V(H)| = k + 1$ and $|E(H)| = k^2 / 2$. -/
theorem even_densest_component_card_and_edges {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    {k : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (hconn : H.Connected)
    (hH : HasRainbowFreeProperColoring (broomGraph k 2) H)
    (hdense : (k - 1) * Fintype.card U < 2 * #H.edgeFinset) :
    Fintype.card U = k + 1 ∧ #H.edgeFinset = k ^ 2 / 2 := by
  obtain ⟨c, hprop, hrf⟩ := hasRainbowFreeProperColoring_iff.1 hH
  obtain ⟨hcard, hedges, _⟩ :=
    even_densest_component_isKEdgeColoring heven hk hconn hprop hrf hdense
  exact ⟨hcard, hedges⟩

private theorem sum_card_edgeFinset_connectedComponents {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (by classical
      exact ∑ C : G.ConnectedComponent, #(C.toSimpleGraph).edgeFinset) = #G.edgeFinset := by
  classical
  let φ : (Σ C : G.ConnectedComponent, (C.toSimpleGraph).edgeSet) → G.edgeSet :=
    fun ⟨_, ⟨e, he⟩⟩ ↦ ⟨Sym2.map Subtype.val e, by
      induction e using Sym2.ind with | _ u v => exact he⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨C₁, ⟨e₁, he₁⟩⟩ ⟨C₂, ⟨e₂, he₂⟩⟩ hval
      have hsym : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ := congrArg Subtype.val hval
      clear hval
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      change s(u₁.1, v₁.1) = s(u₂.1, v₂.1) at hsym
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hC : C₁ = C₂ := u₁.2.symm.trans (hu ▸ u₂.2)
        subst hC
        have hu' : u₁ = u₂ := Subtype.ext hu
        have hv' : v₁ = v₂ := Subtype.ext hv
        subst hu' hv'
        rfl
      · have hC : C₁ = C₂ := u₁.2.symm.trans (hu ▸ v₂.2)
        subst hC
        have hu' : u₁ = v₂ := Subtype.ext hu
        have hv' : v₁ = u₂ := Subtype.ext hv
        subst hu' hv'
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext Sym2.eq_swap))
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      let C := G.connectedComponentMk u
      exact ⟨⟨C, ⟨s(⟨u, rfl⟩, ⟨v, ConnectedComponent.eq.2 he.reachable.symm⟩), he⟩⟩, rfl⟩
  have hcard : Fintype.card (Σ C : G.ConnectedComponent, (C.toSimpleGraph).edgeSet) =
      Fintype.card G.edgeSet := Fintype.card_of_bijective hbij
  rw [Fintype.card_sigma] at hcard
  rw [edgeFinset_card]
  convert hcard using 1
  exact Finset.sum_congr rfl fun C _ ↦ (C.toSimpleGraph).edgeFinset_card

private theorem sum_card_connectedComponents {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (by classical exact ∑ C : G.ConnectedComponent, Fintype.card C) = Fintype.card V := by
  classical
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr G.verticesEquivSigmaConnectedComponent.symm

/-- Global component-by-component edge bound for even $k \ge 4$ (`main.tex`, line 337): every
$n$-vertex graph $G$ admitting a rainbow-$B_{k,2}$-free proper edge-coloring satisfies
$2(k + 1)|E(G)| \le k^2 n$. -/
theorem two_mul_add_one_mul_edges_le_of_even {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (hG : HasRainbowFreeProperColoring (broomGraph k 2) G) :
    2 * (k + 1) * #G.edgeFinset ≤ k ^ 2 * Fintype.card V := by
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      2 * (k + 1) * #(C.toSimpleGraph).edgeFinset ≤ k ^ 2 * Fintype.card C := by
    intro C
    by_cases hdense : (k - 1) * Fintype.card C < 2 * #(C.toSimpleGraph).edgeFinset
    · obtain ⟨hcard, hedges⟩ := even_densest_component_card_and_edges heven hk
        C.connected_toSimpleGraph (hG.connectedComponent C) hdense
      rw [hcard, hedges]
      rcases heven with ⟨r, rfl⟩
      have hsq : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
      have hdiv : (r + r) ^ 2 / 2 = 2 * r * r := by omega
      rw [hdiv, hsq]
      linarith
    · push Not at hdense
      have hstep : (k + 1) * (2 * #(C.toSimpleGraph).edgeFinset) ≤
          (k + 1) * ((k - 1) * Fintype.card C) := Nat.mul_le_mul_left _ hdense
      have hsq : (k + 1) * (k - 1) ≤ k ^ 2 := by
        have h1 : 1 ≤ k := by omega
        zify [h1]
        nlinarith
      calc
        2 * (k + 1) * #(C.toSimpleGraph).edgeFinset
          = (k + 1) * (2 * #(C.toSimpleGraph).edgeFinset) := by ring
        _ ≤ (k + 1) * ((k - 1) * Fintype.card C) := hstep
        _ = (k + 1) * (k - 1) * Fintype.card C := by ring
        _ ≤ k ^ 2 * Fintype.card C := Nat.mul_le_mul_right _ hsq
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun C _ ↦ hcomp C
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hedge_eq' : ∑ C : G.ConnectedComponent, #(C.toSimpleGraph).edgeFinset = #G.edgeFinset := by
    convert sum_card_edgeFinset_connectedComponents G
  have hcard_eq' : ∑ C : G.ConnectedComponent, Fintype.card C = Fintype.card V := by
    convert sum_card_connectedComponents G
  rw [hedge_eq', hcard_eq'] at hsum
  exact hsum

/-- Maximum-degree observation (`main.tex`, line 340): for every even $k$, every subgraph $H$ of
$K_{k+1}$ with exactly $k^2 / 2$ edges contains a vertex of degree $k$ and satisfies
$\Delta(H) = k$. -/
theorem exists_degree_eq_k_of_card_edges_eq_sq_div_two {U : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj] {k : ℕ}
    (heven : Even k) (hcard : Fintype.card U = k + 1)
    (hedges : #H.edgeFinset = k ^ 2 / 2) :
    (∃ v : U, H.degree v = k) ∧ H.maxDegree = k := by
  have hdeg_le : ∀ v : U, H.degree v ≤ k := fun v ↦ by
    have hlt : H.degree v < k + 1 := hcard ▸ H.degree_lt_card_verts v
    omega
  have hmax_le : H.maxDegree ≤ k := H.maxDegree_le_of_forall_degree_le k hdeg_le
  have hex : ∃ v : U, H.degree v = k := by
    rcases heven with ⟨r, rfl⟩
    by_cases hr : r = 0
    · subst hr
      obtain ⟨v⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card U)
      exact ⟨v, Nat.eq_zero_of_le_zero (hdeg_le v)⟩
    · have hdense : (r + r - 1) * Fintype.card U < 2 * #H.edgeFinset := by
        rw [hcard, hedges]
        have h1 := even_pred_mul_succ (r := r) (by omega)
        have h2 := even_sq_div_two_mul_two (r := r)
        omega
      obtain ⟨v, hv⟩ := exists_vertex_ge_degree_of_mul_lt (d := r + r - 1) hdense
      exact ⟨v, by have := hdeg_le v; omega⟩
  refine ⟨hex, le_antisymm hmax_le ?_⟩
  obtain ⟨v, hv⟩ := hex
  exact hv ▸ H.degree_le_maxDegree v

end EvenDensestComponent

/-! ### 3. Claim 1: rainbow $B_{k,2}$ iff degree $k - 1$ -/

section ClaimOne

/-- Claim 1 (`main.tex`, lines 342–352): let $k \ge 4$ be even and let $H$ be a
graph on $k + 1$ vertices with $k^2 / 2$ edges equipped with a proper $k$-edge-coloring $c$. Then
$(H, c)$ contains a rainbow copy of $B_{k,2}$ if and only if $H$ contains a vertex of degree
$k - 1$. -/
theorem exists_rainbowCopy_broomGraph_two_iff_exists_degree_sub_one {U α : Type*} [Fintype U]
    {H : SimpleGraph U} [DecidableRel H.Adj]
    {k : ℕ} (heven : Even k) (hk : 4 ≤ k)
    (hcard : Fintype.card U = k + 1) (hedges : #H.edgeFinset = k ^ 2 / 2)
    {c : H.EdgeLabeling α} (hprop : H.IsProperEdgeColoring c) (hkcol : IsKEdgeColoring H k c) :
    (∃ f : Copy (broomGraph k 2) H, IsRainbowCopy c f) ↔ ∃ u : U, H.degree u = k - 1 := by
  classical
  obtain ⟨hfin_range, hncard_range⟩ := isKEdgeColoring_iff.1 hkcol
  change (Set.range (edgeColor c)).Finite at hfin_range
  change (Set.range (edgeColor c)).ncard = k at hncard_range
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨w, x, u, hwx, hxu, S, hne_wx, hne_xu, hne_wu, hS_card, hw_not, hx_not, hu_not,
      hS_adj, hcol_wx_xu, hcol_bristle, hcol_inj⟩ :=
      exists_handle_bristles_of_rainbowCopy_broomGraph_two (by omega) hf
    refine ⟨u, ?_⟩
    have hS_sub : insert x S ⊆ H.neighborFinset u := by
      intro z hz
      rw [Finset.mem_insert] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | hzS
      · exact hxu.symm
      · exact hS_adj z hzS
    have hdeg_ge : k - 1 ≤ H.degree u := by
      have h1 := Finset.card_le_card hS_sub
      rw [Finset.card_insert_of_notMem hx_not, hS_card, card_neighborFinset_eq_degree] at h1
      omega
    have hnot_uw : ¬ H.Adj u w := by
      intro huw
      let C_bristle : Finset α := S.attach.image fun z ↦ c.get u z.1 (hS_adj z.1 z.2)
      have hCb_card : #C_bristle = k - 2 := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, hS_card]
        · intro z₁ z₂ heq
          exact Subtype.ext (hcol_inj z₁.1 z₁.2 z₂.1 z₂.2 (hS_adj z₁.1 z₁.2) (hS_adj z₂.1 z₂.2) heq)
      let c_wx := c.get w x hwx
      let c_xu := c.get x u hxu
      let c_uw := c.get u w huw
      have hwx_not : c_wx ∉ C_bristle := by
        rw [Finset.mem_image]; rintro ⟨⟨z, hz⟩, _, heq⟩
        exact (hcol_bristle z hz (hS_adj z hz)).1 heq
      have hxu_not : c_xu ∉ C_bristle := by
        rw [Finset.mem_image]; rintro ⟨⟨z, hz⟩, _, heq⟩
        exact (hcol_bristle z hz (hS_adj z hz)).2 heq
      have huw_not_b : c_uw ∉ C_bristle := by
        rw [Finset.mem_image]; rintro ⟨⟨z, hz⟩, _, heq⟩
        exact hw_not (((isProperEdgeColoring_iff_forall_adj.1 hprop) u z w (hS_adj z hz) huw heq)
          ▸ hz)
      have huw_ne_wx : c_uw ≠ c_wx := fun heq ↦ hne_xu
        ((isProperEdgeColoring_iff_forall_adj.1 hprop) w u x huw.symm hwx
          ((congrArg (edgeColor c) (Subtype.ext Sym2.eq_swap)).trans heq)).symm
      have huw_ne_xu : c_uw ≠ c_xu := fun heq ↦ hne_wx
        ((isProperEdgeColoring_iff_forall_adj.1 hprop) u w x huw hxu.symm
          (heq.trans (congrArg (edgeColor c) (Subtype.ext Sym2.eq_swap))))
      let D : Finset α := insert c_uw (insert c_wx (insert c_xu C_bristle))
      have hD_card : #D = k + 1 := by
        have hwx_xu : c_wx ≠ c_xu := hcol_wx_xu
        rw [Finset.card_insert_of_notMem (by simp [huw_ne_wx, huw_ne_xu, huw_not_b]),
          Finset.card_insert_of_notMem (by simp [hwx_xu, hwx_not]),
          Finset.card_insert_of_notMem hxu_not, hCb_card]
        omega
      have hD_sub : (D : Set α) ⊆ Set.range (edgeColor c) := by
        intro a ha
        simp only [D, Finset.mem_coe, Finset.mem_insert] at ha
        rcases ha with rfl | rfl | rfl | hb
        · exact ⟨⟨s(u, w), huw⟩, rfl⟩
        · exact ⟨⟨s(w, x), hwx⟩, rfl⟩
        · exact ⟨⟨s(x, u), hxu⟩, rfl⟩
        · obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.1 hb
          exact ⟨⟨s(u, z), hS_adj z hz⟩, rfl⟩
      have hle := Set.ncard_le_ncard hD_sub hfin_range
      rw [Set.ncard_coe_finset, hD_card, hncard_range] at hle
      omega
    have hsub_u : H.neighborFinset u ⊆ (Finset.univ.erase u).erase w := fun z hz ↦ by
      rw [mem_neighborFinset] at hz
      exact Finset.mem_erase.2 ⟨fun hzw ↦ hnot_uw (hzw ▸ hz),
        Finset.mem_erase.2 ⟨hz.ne', Finset.mem_univ z⟩⟩
    have hdeg_le' : H.degree u ≤ k - 1 := by
      have h1 := Finset.card_le_card hsub_u
      rw [card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne_wu, Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard] at h1
      omega
    omega
  · rintro ⟨u, hdeg_u⟩
    let C : Finset α := hfin_range.toFinset
    have hC_card : #C = k := by rw [← Set.ncard_eq_toFinset_card _ hfin_range, hncard_range]
    rcases heven with ⟨r, hr⟩
    have hsq : k ^ 2 / 2 = k * r := by
      subst hr
      have : (r + r) ^ 2 = 2 * ((r + r) * r) := by ring
      omega
    have hE_eq := colorClass_card_eq_of_sum_eq hprop
      (by omega : Fintype.card U / 2 = r)
      (fun e ↦ (Set.Finite.mem_toFinset hfin_range).2 ⟨e, rfl⟩)
      (by rw [hedges, hsq, hC_card])
    let uCols : Finset α := (H.neighborFinset u).attach.image fun z ↦
      c.get u z.1 ((H.mem_neighborFinset u z.1).1 z.2)
    have huCols_card : #uCols = k - 1 := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, card_neighborFinset_eq_degree, hdeg_u]
      · intro z₁ z₂ heq
        exact Subtype.ext ((isProperEdgeColoring_iff_forall_adj.1 hprop) u z₁.1 z₂.1
          ((H.mem_neighborFinset u z₁.1).1 z₁.2) ((H.mem_neighborFinset u z₂.1).1 z₂.2) heq)
    have huCols_sub : uCols ⊆ C := by
      intro a ha
      obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.1 ha
      exact (Set.Finite.mem_toFinset hfin_range).2 ⟨⟨s(u, z), (H.mem_neighborFinset u z).1 hz⟩, rfl⟩
    obtain ⟨c₁, hc₁_diff⟩ := Finset.card_pos.1 (by
      rw [Finset.card_sdiff_of_subset huCols_sub, hC_card, huCols_card]; omega : 0 < #(C \ uCols))
    have hc₁_C : c₁ ∈ C := (Finset.mem_sdiff.1 hc₁_diff).1
    have hc₁_not_u : c₁ ∉ uCols := (Finset.mem_sdiff.1 hc₁_diff).2
    have hnon_card : #((Finset.univ.erase u) \ H.neighborFinset u) = 1 := by
      have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun z hz ↦
        Finset.mem_erase.2 ⟨((H.mem_neighborFinset u z).1 hz).ne', Finset.mem_univ z⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, hcard, card_neighborFinset_eq_degree, hdeg_u]
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.1 hnon_card
    have hw_mem : w ∈ (Finset.univ.erase u) \ H.neighborFinset u :=
      hw_eq ▸ Finset.mem_singleton_self w
    have hw_ne_u : w ≠ u := (Finset.mem_erase.1 (Finset.mem_sdiff.1 hw_mem).1).1
    have hnot_uw : ¬ H.Adj u w := fun h ↦
      (Finset.mem_sdiff.1 hw_mem).2 ((H.mem_neighborFinset u w).2 h)
    have hadj_u_of_ne : ∀ z : U, z ≠ u → z ≠ w → H.Adj u z := fun z hzu hzw ↦ by
      by_contra hnot
      have hz_mem : z ∈ (Finset.univ.erase u) \ H.neighborFinset u :=
        Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hzu, Finset.mem_univ z⟩,
          fun h ↦ hnot ((H.mem_neighborFinset u z).1 h)⟩
      exact hzw (Finset.mem_singleton.1 (hw_eq ▸ hz_mem))
    let E₁ : Finset H.edgeSet := Finset.univ.filter fun e : H.edgeSet ↦ edgeColor c e = c₁
    let S₁ : Finset (Sym2 U) := E₁.image Subtype.val
    let V₁ : Finset U := S₁.biUnion Sym2.toFinset
    have hV₁_card : #V₁ = k := by
      have hS₁_card : #S₁ = r := by
        rw [Finset.card_image_of_injective E₁ Subtype.val_injective, hE_eq c₁ hc₁_C]
      have hpair : (S₁ : Set (Sym2 U)).PairwiseDisjoint Sym2.toFinset := by
        intro e₁ he₁ e₂ he₂ hne
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 he₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 he₂
        change Disjoint (x₁ : Sym2 U).toFinset (x₂ : Sym2 U).toFinset
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have hadj : H.lineGraph.Adj x₁ x₂ := lineGraph_adj_iff_exists.2
          ⟨fun h ↦ hne (congrArg Subtype.val h), v, Sym2.mem_toFinset.1 hv₁,
            Sym2.mem_toFinset.1 hv₂⟩
        exact (isProperEdgeColoring_iff.1 hprop) hadj
          ((Finset.mem_filter.1 hx₁).2.trans (Finset.mem_filter.1 hx₂).2.symm)
      rw [Finset.card_biUnion hpair]
      have h2 : ∀ e ∈ S₁, #e.toFinset = 2 := fun e he ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
        exact Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet x.2)
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hS₁_card]
      omega
    have hu_not_V₁ : u ∉ V₁ := by
      intro huV₁
      obtain ⟨e, heS₁, hue⟩ := Finset.mem_biUnion.1 huV₁
      obtain ⟨x, hxE₁, rfl⟩ := Finset.mem_image.1 heS₁
      have hu_mem : u ∈ (x : Sym2 U) := Sym2.mem_toFinset.1 hue
      let z := Sym2.Mem.other hu_mem
      have hx_eq : (x : Sym2 U) = s(u, z) := (Sym2.other_spec hu_mem).symm
      have huz : H.Adj u z := by have h := x.2; rwa [hx_eq, mem_edgeSet] at h
      apply hc₁_not_u
      rw [Finset.mem_image]
      refine ⟨⟨z, (H.mem_neighborFinset u z).2 huz⟩, Finset.mem_attach _ _, ?_⟩
      exact (congrArg (edgeColor c) (Subtype.ext hx_eq.symm)).trans (Finset.mem_filter.1 hxE₁).2
    have hV₁_eq : V₁ = Finset.univ.erase u := by
      refine Finset.eq_of_subset_of_card_le
        (fun z hz ↦ Finset.mem_erase.2 ⟨fun hzu ↦ hu_not_V₁ (hzu ▸ hz), Finset.mem_univ z⟩) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard, hV₁_card]
      omega
    have hw_V₁ : w ∈ V₁ := hV₁_eq ▸ Finset.mem_erase.2 ⟨hw_ne_u, Finset.mem_univ w⟩
    obtain ⟨e, heS₁, hwe⟩ := Finset.mem_biUnion.1 hw_V₁
    obtain ⟨x_edge, hxE₁, rfl⟩ := Finset.mem_image.1 heS₁
    have hw_mem_e : w ∈ (x_edge : Sym2 U) := Sym2.mem_toFinset.1 hwe
    let x := Sym2.Mem.other hw_mem_e
    have hx_eq : (x_edge : Sym2 U) = s(w, x) := (Sym2.other_spec hw_mem_e).symm
    have hwx : H.Adj w x := by have h := x_edge.2; rwa [hx_eq, mem_edgeSet] at h
    have hc_wx : c.get w x hwx = c₁ :=
      (congrArg (edgeColor c) (Subtype.ext hx_eq.symm)).trans (Finset.mem_filter.1 hxE₁).2
    have hux : H.Adj u x := hadj_u_of_ne x (fun hxu ↦ hnot_uw (hxu ▸ hwx.symm)) hwx.ne'
    let S : Finset U := (H.neighborFinset u).erase x
    have hS_card : #S = k - 2 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset u x).2 hux),
        card_neighborFinset_eq_degree, hdeg_u]
      omega
    have hS_adj : ∀ z ∈ S, H.Adj u z := fun z hz ↦
      (H.mem_neighborFinset u z).1 (Finset.mem_of_mem_erase hz)
    exact exists_rainbowCopy_broomGraph_two_of_handle_bristles hprop (by omega) hw_ne_u hwx hux.symm
      S hS_card hS_adj (fun hwS ↦ hnot_uw (hS_adj w hwS)) (fun hxS ↦ (Finset.mem_erase.1 hxS).1 rfl)
      (fun z hzS hz hceq ↦ hc₁_not_u (Finset.mem_image.2
        ⟨⟨z, (H.mem_neighborFinset u z).2 hz⟩, Finset.mem_attach _ _, hceq.trans hc_wx⟩))

end ClaimOne

/-! ### 4. Claim 2: existence of good subgraphs -/

section ClaimTwo

private theorem card_edgeFinset_add_compl {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] :
    #H.edgeFinset + #Hᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have h1 : ∑ v : V, (H.degree v + Hᶜ.degree v) = ∑ _v : V, (Fintype.card V - 1) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [degree_compl]
    have hle : H.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (H.degree_lt_card_verts v)
    omega
  rw [Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  have hch : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  omega

/-- Complement characterization of `IsGoodSubgraph`: for even $k \ge 2$ on a $(k + 1)$-vertex
type $V$, $H$ is good if and only if $|E(H^c)| = k / 2$ and $H^c$ has no vertex of degree $1$. -/
theorem isGoodSubgraph_iff_compl {V : Type*} [Fintype V]
    {k : ℕ} (heven : Even k) (hk : 2 ≤ k) (hcard : Fintype.card V = k + 1)
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] :
    IsGoodSubgraph k H ↔ #Hᶜ.edgeFinset = k / 2 ∧ ∀ v : V, Hᶜ.degree v ≠ 1 := by
  rw [isGoodSubgraph_iff, and_iff_right hcard]
  have hsum := card_edgeFinset_add_compl H
  rw [hcard, Nat.choose_two_right] at hsum
  rcases heven with ⟨r, rfl⟩
  have hch : (r + r + 1) * (r + r + 1 - 1) / 2 = 2 * r * r + r := by
    have : (r + r + 1) * (r + r + 1 - 1) = 2 * (2 * r * r + r) := by
      have : r + r + 1 - 1 = 2 * r := by omega
      rw [this]; ring
    omega
  have hsq : (r + r) ^ 2 / 2 = 2 * r * r := by
    have : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
    omega
  have hhalf : (r + r) / 2 = r := by omega
  have hsum' : #H.edgeFinset + #Hᶜ.edgeFinset = 2 * r * r + r := by
    rw [hch] at hsum
    exact hsum
  have hdeg : ∀ v : V, H.degree v + Hᶜ.degree v = r + r := by
    intro v
    rw [degree_compl, hcard]
    have hlt : H.degree v < r + r + 1 := hcard ▸ H.degree_lt_card_verts v
    omega
  rw [hsq, hhalf]
  constructor
  · rintro ⟨hedges, hno⟩
    refine ⟨by omega, fun v hv ↦ ?_⟩
    have := hdeg v
    have := hno v
    omega
  · rintro ⟨hcomp, hno⟩
    refine ⟨by omega, fun v hv ↦ ?_⟩
    have := hdeg v
    have := hno v
    omega

/-- No simple graph with $1$ or $2$ edges avoids vertices of degree $1$. -/
private theorem exists_degree_one_of_edges_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpos : 1 ≤ #G.edgeFinset) (hle : #G.edgeFinset ≤ 2) :
    ∃ v : V, G.degree v = 1 := by
  classical
  by_contra hno
  push Not at hno
  have hdeg_ge : ∀ v : V, G.degree v ≠ 0 → 2 ≤ G.degree v := fun v _ ↦ by
    have := hno v; omega
  obtain ⟨e, he⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with | _ u w =>
  have hdu : 2 ≤ G.degree u := hdeg_ge u (by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_pos.2 ⟨w, (G.mem_neighborFinset u w).2 he⟩).ne')
  have hdw : 2 ≤ G.degree w := hdeg_ge w (by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_pos.2 ⟨u, (G.mem_neighborFinset w u).2 he.symm⟩).ne')
  have h2_le : 2 ≤ #(G.neighborFinset u) := by rwa [card_neighborFinset_eq_degree]
  have hu_other : ∃ x ∈ G.neighborFinset u, x ≠ w := by
    by_contra hall
    push Not at hall
    have hsub : G.neighborFinset u ⊆ {w} := fun x hx ↦ Finset.mem_singleton.2 (hall x hx)
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨x, hx_mem, hxw⟩ := hu_other
  have hux : G.Adj u x := (G.mem_neighborFinset u x).1 hx_mem
  have hdx : 2 ≤ G.degree x := hdeg_ge x (by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_pos.2 ⟨u, (G.mem_neighborFinset x u).2 hux.symm⟩).ne')
  have hsum : 6 ≤ ∑ v : V, G.degree v := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun v : V ↦ G.degree v)
      (Finset.subset_univ ({u, w, x} : Finset V))
    have h2 : ∑ v ∈ ({u, w, x} : Finset V), G.degree v =
        G.degree u + G.degree w + G.degree x := by
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · omega
      · rw [Finset.mem_singleton]; exact hxw.symm
      · rw [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨he.ne, hux.ne⟩
    omega
  rw [sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- Claim 2 (part 1, `main.tex`, lines 356–361): $K_3$ has no good subgraph. -/
theorem not_isGoodSubgraph_two {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    ¬ IsGoodSubgraph 2 H := by
  classical
  intro h
  have hcard : Fintype.card V = 3 := (isGoodSubgraph_iff.1 h).1
  have hcomp := (isGoodSubgraph_iff_compl (by decide : Even 2) le_rfl hcard H).1 h
  obtain ⟨v, hv⟩ := exists_degree_one_of_edges_le_two Hᶜ (by omega) (by omega)
  exact hcomp.2 v hv

/-- Claim 2 (part 2, `main.tex`, lines 356–361): $K_5$ has no good subgraph. -/
theorem not_isGoodSubgraph_four {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    ¬ IsGoodSubgraph 4 H := by
  classical
  intro h
  have hcard : Fintype.card V = 5 := (isGoodSubgraph_iff.1 h).1
  have hcomp := (isGoodSubgraph_iff_compl (by decide : Even 4) (by decide) hcard H).1 h
  obtain ⟨v, hv⟩ := exists_degree_one_of_edges_le_two Hᶜ (by omega) (by omega)
  exact hcomp.2 v hv

end ClaimTwo

/-! ### 5. Construction 2.1, failure for even $k$, and Figure 3 -/

section JRConstruction

/-- A component $(H, c)$ of Construction 2.1 (`main.tex`,
lines 245–247): on a $(k + 1)$-vertex type $U$, there is a proper edge-coloring `cTop` of $K_{k+1}$
with $k + 1$ colors and a deleted color `a₀ ∈ Set.range cTop` such that $H$ consists of all edges
of $K_{k+1}$ whose `cTop`-color differs from `a₀`, and $c$ is the restriction of `cTop` to $H$. -/
def IsJRComponent {U α : Type*} [Fintype U] (k : ℕ) (H : SimpleGraph U)
    (c : H.EdgeLabeling α) : Prop :=
  Fintype.card U = k + 1 ∧
    ∃ (cTop : (⊤ : SimpleGraph U).EdgeLabeling α) (a₀ : α),
      (⊤ : SimpleGraph U).IsProperEdgeColoring cTop ∧
      IsKEdgeColoring (⊤ : SimpleGraph U) (k + 1) cTop ∧
      a₀ ∈ Set.range cTop ∧
      (∀ u v : U, H.Adj u v ↔ ∃ h : u ≠ v, cTop.get u v h ≠ a₀) ∧
      (∀ u v : U, (h : H.Adj u v) → c.get u v h = cTop.get u v h.ne)

/-- Propositional unfolding of `IsJRComponent`. -/
lemma isJRComponent_def {U α : Type*} [Fintype U] (k : ℕ) (H : SimpleGraph U)
    (c : H.EdgeLabeling α) :
    IsJRComponent k H c ↔
      Fintype.card U = k + 1 ∧
        ∃ (cTop : (⊤ : SimpleGraph U).EdgeLabeling α) (a₀ : α),
          (⊤ : SimpleGraph U).IsProperEdgeColoring cTop ∧
          IsKEdgeColoring (⊤ : SimpleGraph U) (k + 1) cTop ∧
          a₀ ∈ Set.range cTop ∧
          (∀ u v : U, H.Adj u v ↔ ∃ h : u ≠ v, cTop.get u v h ≠ a₀) ∧
          (∀ u v : U, (h : H.Adj u v) → c.get u v h = cTop.get u v h.ne) :=
  Iff.rfl

@[simp]
theorem isJRComponent_iff {U α : Type*} [Fintype U] {k : ℕ} {H : SimpleGraph U}
    {c : H.EdgeLabeling α} :
    IsJRComponent k H c ↔
      Fintype.card U = k + 1 ∧
        ∃ (cTop : (⊤ : SimpleGraph U).EdgeLabeling α) (a₀ : α),
          (⊤ : SimpleGraph U).IsProperEdgeColoring cTop ∧
          IsKEdgeColoring (⊤ : SimpleGraph U) (k + 1) cTop ∧
          a₀ ∈ Set.range cTop ∧
          (∀ u v : U, H.Adj u v ↔ ∃ h : u ≠ v, cTop.get u v h ≠ a₀) ∧
          (∀ u v : U, (h : H.Adj u v) → c.get u v h = cTop.get u v h.ne) :=
  Iff.rfl

private theorem jrComponent_props {U α : Type*} [Fintype U]
    {k : ℕ} (heven : Even k) (hk : 2 ≤ k)
    {H : SimpleGraph U} [DecidableRel H.Adj] {c : H.EdgeLabeling α}
    (hJR : IsJRComponent k H c) :
    H.IsProperEdgeColoring c ∧
      #H.edgeFinset = k ^ 2 / 2 ∧
      IsKEdgeColoring H k c ∧
      ∃ u : U, H.degree u = k - 1 := by
  classical
  rcases hJR with ⟨hcard, cTop, a₀, hpropTop, hkTop, ha₀_range, hadj_iff, hc_eq⟩
  obtain ⟨hfinTop, hncardTop⟩ := isKEdgeColoring_iff.1 hkTop
  have hfinTop' : (Set.range (edgeColor cTop)).Finite := hfinTop
  have hpropH : H.IsProperEdgeColoring c := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    have h1' : c.get v w₁ h₁ = cTop.get v w₁ h₁.ne := hc_eq v w₁ h₁
    have h2' : c.get v w₂ h₂ = cTop.get v w₂ h₂.ne := hc_eq v w₂ h₂
    exact (isProperEdgeColoring_iff_forall_adj.1 hpropTop) v w₁ w₂ h₁.ne h₂.ne
      (h1'.symm.trans (heq.trans h2'))
  rcases heven with ⟨r, hr⟩
  have hr_pos : 1 ≤ r := by omega
  let CTop : Finset α := hfinTop'.toFinset
  have hCTop_card : #CTop = k + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hfinTop']
    exact hncardTop
  have hTop_edges : #(⊤ : SimpleGraph U).edgeFinset = (k + 1) * r := by
    rw [card_edgeFinset_top_eq_card_choose_two, hcard, Nat.choose_two_right]
    have : (k + 1) * (k + 1 - 1) = 2 * ((k + 1) * r) := by
      have : k + 1 - 1 = 2 * r := by omega
      rw [this]; ring
    omega
  have hE_eq := colorClass_card_eq_of_sum_eq hpropTop (by omega : Fintype.card U / 2 = r)
    (fun e ↦ (Set.Finite.mem_toFinset hfinTop').2 ⟨e, rfl⟩)
    (by rw [hTop_edges, hCTop_card])
  have ha₀_CTop : a₀ ∈ CTop := hfinTop'.mem_toFinset.2 ha₀_range
  have hmemH : ∀ e : (⊤ : SimpleGraph U).edgeSet, e.1 ∈ H.edgeSet ↔ edgeColor cTop e ≠ a₀ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, hadj_iff]
    exact ⟨fun ⟨_, hne⟩ ↦ hne, fun hne ↦ ⟨he, hne⟩⟩
  have hH_edges : #H.edgeFinset = k ^ 2 / 2 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (⊤ : SimpleGraph U).edgeSet))
      (p := fun e : (⊤ : SimpleGraph U).edgeSet ↦ edgeColor cTop e = a₀)
    have hpos : #(Finset.univ.filter fun e : (⊤ : SimpleGraph U).edgeSet ↦
        ¬ edgeColor cTop e = a₀) = #H.edgeFinset := by
      rw [← card_edgeSet, ← Finset.card_univ]
      refine Finset.card_bij
        (fun e he ↦ (⟨e.1, (hmemH e).2 (Finset.mem_filter.1 he).2⟩ : H.edgeSet))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H.edgeSet → Sym2 U) h))
        (fun ⟨e, he⟩ _ ↦ ?_)
      have heTop : e ∈ (⊤ : SimpleGraph U).edgeSet := by
        induction e using Sym2.ind with | _ a b => exact he.ne
      exact ⟨⟨e, heTop⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmemH ⟨e, heTop⟩).1 he⟩, rfl⟩
    rw [hpos, hE_eq a₀ ha₀_CTop, Finset.card_univ, card_edgeSet, hTop_edges] at hpart
    have hkr : (k + 1) * r = k * r + r := by ring
    have hsq : k ^ 2 / 2 = k * r := by
      subst hr
      have : (r + r) ^ 2 = 2 * ((r + r) * r) := by ring
      omega
    omega
  have hkcolH : IsKEdgeColoring H k c := by
    rw [isKEdgeColoring_iff]
    refine ⟨Set.finite_range (edgeColor c), ?_⟩
    have hrange : Set.range (edgeColor c) = ((CTop.erase a₀ : Finset α) : Set α) := by
      ext a
      rw [Set.mem_range, Finset.mem_coe, Finset.mem_erase, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨e, he⟩, rfl⟩
        induction e using Sym2.ind with | _ x y =>
        have h1 : c.get x y he = cTop.get x y he.ne := hc_eq x y he
        have h2 : cTop.get x y he.ne ≠ a₀ := ((hadj_iff x y).1 he).choose_spec
        exact ⟨by change c.get x y he ≠ a₀; rw [h1]; exact h2, ⟨⟨s(x, y), he.ne⟩, h1.symm⟩⟩
      · rintro ⟨ha_ne, ⟨⟨e, heTop⟩, rfl⟩⟩
        induction e using Sym2.ind with | _ x y =>
        have hxyH : H.Adj x y := (hadj_iff x y).2 ⟨heTop, ha_ne⟩
        exact ⟨⟨s(x, y), hxyH⟩, hc_eq x y hxyH⟩
    change (Set.range (edgeColor c)).ncard = k
    rw [hrange, Set.ncard_coe_finset, Finset.card_erase_of_mem ha₀_CTop, hCTop_card]
    omega
  have hex_deg : ∃ u : U, H.degree u = k - 1 := by
    have hE₀_pos :
        0 < #(Finset.univ.filter fun e : (⊤ : SimpleGraph U).edgeSet ↦ edgeColor cTop e = a₀) := by
      rw [hE_eq a₀ ha₀_CTop]; omega
    obtain ⟨⟨e₀, he₀⟩, hmem₀⟩ := Finset.card_pos.1 hE₀_pos
    have hc₀ : edgeColor cTop ⟨e₀, he₀⟩ = a₀ := (Finset.mem_filter.1 hmem₀).2
    clear hmem₀
    induction e₀ using Sym2.ind with | _ u w =>
    have hne_uw : u ≠ w := he₀
    refine ⟨u, ?_⟩
    have hns : H.neighborFinset u = (Finset.univ.erase u).erase w := by
      ext z
      rw [mem_neighborFinset, hadj_iff, Finset.mem_erase, Finset.mem_erase,
        and_iff_left (Finset.mem_univ z)]
      constructor
      · rintro ⟨huz, hcol_ne⟩
        exact ⟨fun hzw ↦ hcol_ne (hzw ▸ hc₀), huz.symm⟩
      · rintro ⟨hzw, hzu⟩
        refine ⟨hzu.symm, fun hcol_eq ↦ hzw ?_⟩
        exact (isProperEdgeColoring_iff_forall_adj.1 hpropTop) u z w hzu.symm hne_uw
          (hcol_eq.trans hc₀.symm)
    rw [← card_neighborFinset_eq_degree, hns,
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne_uw.symm, Finset.mem_univ w⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
    omega
  exact ⟨hpropH, hH_edges, hkcolH, hex_deg⟩

/-- Failure of Construction 2.1 for every even $k \ge 2$ (`main.tex`, lines 249 and 318): no
component obtained by deleting one color class from a proper $(k + 1)$-edge-coloring of $K_{k+1}$
is rainbow-$B_{k,2}$-free. -/
theorem not_isRainbowFree_of_isJRComponent {U α : Type*} [Fintype U]
    {k : ℕ} (heven : Even k) (hk : 2 ≤ k)
    {H : SimpleGraph U} {c : H.EdgeLabeling α}
    (hJR : IsJRComponent k H c) :
    ¬ IsRainbowFree (broomGraph k 2) H c := by
  classical
  have hcard : Fintype.card U = k + 1 := hJR.1
  obtain ⟨hpropH, hH_edges, hkcolH, u, hdeg_u⟩ := jrComponent_props heven hk hJR
  by_cases hk2 : k = 2
  · subst hk2
    have hns_card : #(H.neighborFinset u) = 1 := by rwa [card_neighborFinset_eq_degree]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.1 hns_card
    have huz : H.Adj u z := (H.mem_neighborFinset u z).1 (hz_eq ▸ Finset.mem_singleton_self z)
    have hthird : #((Finset.univ.erase u).erase z) = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huz.ne', Finset.mem_univ z⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.1 hthird
    have hw_mem : w ∈ (Finset.univ.erase u).erase z := hw_eq ▸ Finset.mem_singleton_self w
    have hwz_ne : w ≠ z := (Finset.mem_erase.1 hw_mem).1
    have hwu_ne : w ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hw_mem).2).1
    have hnot_uw : ¬ H.Adj u w := fun h ↦
      hwz_ne (Finset.mem_singleton.1 (hz_eq ▸ (H.mem_neighborFinset u w).2 h))
    have hmem3 : ∀ a : U, a = u ∨ a = z ∨ a = w := fun a ↦ by
      by_cases h1 : a = u <;> [exact Or.inl h1; by_cases h2 : a = z <;>
        [exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Finset.mem_singleton.1 (hw_eq ▸
          Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ a⟩⟩)))]]
    have hwz : H.Adj w z := by
      by_contra hnot_wz
      have hsub : H.edgeFinset ⊆ {s(u, z)} := by
        intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with | _ a b =>
        rw [Finset.mem_singleton, Sym2.eq_iff]
        rcases hmem3 a with rfl | rfl | rfl <;> rcases hmem3 b with rfl | rfl | rfl
        all_goals first
          | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          | exact False.elim (he.ne rfl) | exact False.elim (hnot_uw he)
          | exact False.elim (hnot_uw he.symm) | exact False.elim (hnot_wz he)
          | exact False.elim (hnot_wz he.symm)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    obtain ⟨f, hf⟩ := exists_rainbowCopy_broomGraph_two_of_handle_bristles
      hpropH le_rfl hwu_ne hwz huz.symm ∅ rfl (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
      (Finset.notMem_empty _) (Finset.notMem_empty _)
      (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
    exact fun hrf ↦ hrf f hf
  · have hk4 : 4 ≤ k := by rcases heven with ⟨r, rfl⟩; omega
    intro hrf
    obtain ⟨f, hf⟩ := (exists_rainbowCopy_broomGraph_two_iff_exists_degree_sub_one
      heven hk4 hcard hH_edges hpropH hkcolH).2 ⟨u, hdeg_u⟩
    exact hrf f hf

/-- The $n$-vertex graph of Construction 2.1 (`main.tex`,
lines 245–247): `n / (k + 1)` disjoint copies of a component `H` together with `n % (k + 1)`
isolated vertices. -/
@[expose] def jrConstructionGraph {U : Type*} (k n : ℕ) (H : SimpleGraph U) :
    SimpleGraph ((Fin (n / (k + 1)) × U) ⊕ Fin (n % (k + 1))) where
  Adj x y := match x, y with
    | .inl p₁, .inl p₂ => p₁.1 = p₂.1 ∧ H.Adj p₁.2 p₂.2
    | _, _ => False
  symm := ⟨fun {x y} h ↦ by
    cases x <;> cases y
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl p => exact H.loopless.irrefl p.2 h.2
    | inr _ => exact False.elim h⟩

/-- Propositional unfolding of `jrConstructionGraph` adjacency. -/
lemma jrConstructionGraph_adj_def {U : Type*} (k n : ℕ) (H : SimpleGraph U)
    (x y : (Fin (n / (k + 1)) × U) ⊕ Fin (n % (k + 1))) :
    (jrConstructionGraph k n H).Adj x y ↔
      match x, y with
      | .inl p₁, .inl p₂ => p₁.1 = p₂.1 ∧ H.Adj p₁.2 p₂.2
      | _, _ => False :=
  Iff.rfl

@[simp]
theorem jrConstructionGraph_adj_inl_inl {U : Type*} {k n : ℕ} {H : SimpleGraph U}
    {p₁ p₂ : Fin (n / (k + 1)) × U} :
    (jrConstructionGraph k n H).Adj (.inl p₁) (.inl p₂) ↔
      p₁.1 = p₂.1 ∧ H.Adj p₁.2 p₂.2 :=
  Iff.rfl

@[simp]
theorem jrConstructionGraph_adj_inl_inr {U : Type*} {k n : ℕ} {H : SimpleGraph U}
    {p : Fin (n / (k + 1)) × U} {j : Fin (n % (k + 1))} :
    ¬ (jrConstructionGraph k n H).Adj (.inl p) (.inr j) :=
  id

@[simp]
theorem jrConstructionGraph_adj_inr_inl {U : Type*} {k n : ℕ} {H : SimpleGraph U}
    {j : Fin (n % (k + 1))} {p : Fin (n / (k + 1)) × U} :
    ¬ (jrConstructionGraph k n H).Adj (.inr j) (.inl p) :=
  id

@[simp]
theorem jrConstructionGraph_adj_inr_inr {U : Type*} {k n : ℕ} {H : SimpleGraph U}
    {j₁ j₂ : Fin (n % (k + 1))} :
    ¬ (jrConstructionGraph k n H).Adj (.inr j₁) (.inr j₂) :=
  id

instance instDecidableRelJrConstructionGraph {U : Type*} (k n : ℕ)
    (H : SimpleGraph U) [DecidableRel H.Adj] :
    DecidableRel (jrConstructionGraph k n H).Adj :=
  fun x y ↦ match x, y with
    | .inl p₁, .inl p₂ =>
      decidable_of_iff' (p₁.1 = p₂.1 ∧ H.Adj p₁.2 p₂.2) jrConstructionGraph_adj_inl_inl
    | .inl _, .inr _ => isFalse jrConstructionGraph_adj_inl_inr
    | .inr _, .inl _ => isFalse jrConstructionGraph_adj_inr_inl
    | .inr _, .inr _ => isFalse jrConstructionGraph_adj_inr_inr

/-- The inherited edge-coloring on `jrConstructionGraph k n H` assigning to each edge in copy `i`
its color under `c : H.EdgeLabeling α`. -/
def jrConstructionColoring {U α : Type*} (k n : ℕ) {H : SimpleGraph U}
    (c : H.EdgeLabeling α) : (jrConstructionGraph k n H).EdgeLabeling α :=
  EdgeLabeling.mk
    (fun x y hadj ↦ match x, y with
      | .inl p₁, .inl p₂ => c.get p₁.2 p₂.2 hadj.2
      | .inl _, .inr _ => False.elim hadj
      | .inr _, _ => False.elim hadj)
    (fun x y hadj ↦ by
      cases x <;> cases y
      · exact c.get_comm _ _ hadj.2.symm
      · exact False.elim hadj
      · exact False.elim hadj
      · exact False.elim hadj)

@[simp]
theorem jrConstructionColoring_get_inl {U α : Type*} {k n : ℕ} {H : SimpleGraph U}
    {c : H.EdgeLabeling α} {p₁ p₂ : Fin (n / (k + 1)) × U}
    (h : (jrConstructionGraph k n H).Adj (.inl p₁) (.inl p₂)) :
    (jrConstructionColoring k n c).get (.inl p₁) (.inl p₂) h = c.get p₁.2 p₂.2 h.2 := by
  dsimp [jrConstructionColoring]
  exact EdgeLabeling.get_mk _ _ (Sum.inl p₁) (Sum.inl p₂) h

private theorem card_edgeFinset_jrConstructionGraph {U : Type*} [Fintype U]
    (k n : ℕ) (H : SimpleGraph U) [DecidableRel H.Adj] :
    #(jrConstructionGraph k n H).edgeFinset = (n / (k + 1)) * #H.edgeFinset := by
  classical
  let G := jrConstructionGraph k n H
  let φ : Fin (n / (k + 1)) × H.edgeSet → G.edgeSet :=
    fun ⟨i, ⟨e, he⟩⟩ ↦ ⟨Sym2.map (fun u ↦ Sum.inl (i, u)) e, by
      induction e using Sym2.ind with | _ u v => exact ⟨rfl, he⟩⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨i₁, ⟨e₁, he₁⟩⟩ ⟨i₂, ⟨e₂, he₂⟩⟩ hval
      have hsym : Sym2.map (fun u ↦ Sum.inl (i₁, u)) e₁ =
          Sym2.map (fun u ↦ Sum.inl (i₂, u)) e₂ := congrArg Subtype.val hval
      clear hval
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      change s(Sum.inl (i₁, u₁), Sum.inl (i₁, v₁)) =
        s(Sum.inl (i₂, u₂), Sum.inl (i₂, v₂)) at hsym
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases Sum.inl.inj h1 with ⟨rfl, rfl⟩
        rcases Sum.inl.inj h2 with ⟨_, rfl⟩
        rfl
      · rcases Sum.inl.inj h1 with ⟨rfl, rfl⟩
        rcases Sum.inl.inj h2 with ⟨_, rfl⟩
        exact Prod.ext rfl (Subtype.ext Sym2.eq_swap)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ x y =>
      cases x with
      | inr _ => exact False.elim he
      | inl p₁ =>
        cases y with
        | inr _ => exact False.elim he
        | inl p₂ =>
          rcases p₁ with ⟨i₁, u₁⟩; rcases p₂ with ⟨i₂, u₂⟩
          rcases he with ⟨hi, hadj⟩
          dsimp at hi hadj; subst hi
          exact ⟨⟨i₁, ⟨s(u₁, u₂), hadj⟩⟩, rfl⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  have hG : #G.edgeFinset = Fintype.card G.edgeSet := by convert G.edgeFinset_card
  have hH : #H.edgeFinset = Fintype.card H.edgeSet := by convert H.edgeFinset_card
  rw [hG, hH]
  exact hcard.symm

/-- Full $n$-vertex refutation of Construction 2.1 (`main.tex`,
lines 245–247, 249, and 318): for every even $k \ge 2$, every $n \ge k + 1$, and every
Construction 2.1 component $(H, c)$, taking $\lfloor n / (k + 1) \rfloor$ disjoint copies of
$(H, c)$ together with $n \bmod (k + 1)$ isolated vertices yields a properly edge-colored
$n$-vertex graph with $\lfloor n / (k + 1) \rfloor \cdot (k^2 / 2)$ edges that is not
rainbow-$B_{k,2}$-free. -/
theorem not_isRainbowFree_jrConstruction {U α : Type*} [Fintype U]
    {k n : ℕ} (heven : Even k) (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    {H : SimpleGraph U} [DecidableRel H.Adj] {c : H.EdgeLabeling α}
    (hJR : IsJRComponent k H c) :
    Fintype.card ((Fin (n / (k + 1)) × U) ⊕ Fin (n % (k + 1))) = n ∧
      #(jrConstructionGraph k n H).edgeFinset = (n / (k + 1)) * (k ^ 2 / 2) ∧
      (jrConstructionGraph k n H).IsProperEdgeColoring (jrConstructionColoring k n c) ∧
      ¬ IsRainbowFree (broomGraph k 2) (jrConstructionGraph k n H)
        (jrConstructionColoring k n c) := by
  obtain ⟨hpropH, hH_edges, _, _⟩ := jrComponent_props heven hk hJR
  have hcard_verts : Fintype.card ((Fin (n / (k + 1)) × U) ⊕ Fin (n % (k + 1))) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hJR.1]
    rw [Nat.mul_comm (n / (k + 1)) (k + 1)]
    exact Nat.div_add_mod n (k + 1)
  have hcard_edges : #(jrConstructionGraph k n H).edgeFinset = (n / (k + 1)) * (k ^ 2 / 2) := by
    rw [card_edgeFinset_jrConstructionGraph, hH_edges]
  have hpropG :
      (jrConstructionGraph k n H).IsProperEdgeColoring (jrConstructionColoring k n c) := by
    rw [isProperEdgeColoring_iff_forall_adj]
    rintro (pv | _) (pw₁ | _) (pw₂ | _) h₁ h₂ heq <;>
      try exact False.elim h₁
    · have heqH : c.get pv.2 pw₁.2 h₁.2 = c.get pv.2 pw₂.2 h₂.2 :=
        (jrConstructionColoring_get_inl h₁).symm.trans
          (heq.trans (jrConstructionColoring_get_inl h₂))
      have hu := (isProperEdgeColoring_iff_forall_adj.1 hpropH) pv.2 pw₁.2 pw₂.2
        h₁.2 h₂.2 heqH
      exact congrArg Sum.inl (Prod.ext (h₁.1.symm.trans h₂.1) hu)
    · exact False.elim h₂
  have hnot_rf :
      ¬ IsRainbowFree (broomGraph k 2) (jrConstructionGraph k n H)
        (jrConstructionColoring k n c) := by
    intro hrf
    let i₀ : Fin (n / (k + 1)) := ⟨0, Nat.div_pos hn (Nat.succ_pos k)⟩
    let g : Copy H (jrConstructionGraph k n H) :=
      ⟨⟨fun u ↦ .inl (i₀, u), fun {_ _} h ↦ ⟨rfl, h⟩⟩,
        fun _ _ h ↦ congrArg Prod.snd (Sum.inl.inj h)⟩
    have hpull : (jrConstructionColoring k n c).pullback g.toHom = c := by
      refine EdgeLabeling.ext_get fun u v h ↦ ?_
      exact jrConstructionColoring_get_inl (p₁ := (i₀, u)) (p₂ := (i₀, v)) ⟨rfl, h⟩
    have hrfH : IsRainbowFree (broomGraph k 2) H c := by
      rw [← hpull]
      exact hrf.pullback_copy g
    exact not_isRainbowFree_of_isJRComponent heven hk hJR hrfH
  exact ⟨hcard_verts, hcard_edges, hpropG, hnot_rf⟩

/-- The $5$-edge-coloring of $K_5$ underlying Figure 3 (`main.tex`, lines 257–306),
with vertices `0 = x`, `1 = y`, `2 = z`, `3 = u`, `4 = v` and colors `0 = red`, `1 = cadmium`,
`2 = forest`, `3 = blue`, `4 = deleted` (deleted class `{xu, yz}`). -/
private def fig3TopColor (i j : Fin 5) : Fin 5 :=
  match i.val, j.val with
  | 1, 4 | 4, 1 | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 3, 4 | 4, 3 => 1
  | 0, 4 | 4, 0 | 1, 3 | 3, 1 => 2
  | 2, 4 | 4, 2 | 0, 1 | 1, 0 => 3
  | _, _ => 4

private lemma fig3TopColor_symm (i j : Fin 5) : fig3TopColor j i = fig3TopColor i j := by
  revert i j
  decide

private lemma fig3TopColor_proper (v w₁ w₂ : Fin 5)
    (h₁ : v ≠ w₁) (h₂ : v ≠ w₂) (heq : fig3TopColor v w₁ = fig3TopColor v w₂) :
    w₁ = w₂ := by
  revert v w₁ w₂
  decide

/-- The explicit $5$-vertex graph of Figure 3 (`main.tex`, lines 257–306) obtained
by deleting the fifth color class $\{xu, yz\}$ from a proper $5$-edge-coloring of $K_5$, with
vertices `0 = x`, `1 = y`, `2 = z`, `3 = u`, `4 = v`. -/
def jrCounterexampleFour : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ fig3TopColor i j ≠ 4
  symm := ⟨fun {i j} ⟨hne, hc⟩ ↦ ⟨hne.symm, by rwa [fig3TopColor_symm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Propositional unfolding of `jrCounterexampleFour` adjacency. -/
lemma jrCounterexampleFour_adj_def (i j : Fin 5) :
    jrCounterexampleFour.Adj i j ↔
      i ≠ j ∧ ¬ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by
  change (i ≠ j ∧ fig3TopColor i j ≠ 4) ↔ _
  revert i j
  decide

@[simp]
theorem jrCounterexampleFour_adj {i j : Fin 5} :
    jrCounterexampleFour.Adj i j ↔
      i ≠ j ∧ ¬ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) :=
  jrCounterexampleFour_adj_def i j

instance instDecidableRelJrCounterexampleFour : DecidableRel jrCounterexampleFour.Adj :=
  fun i j ↦ decidable_of_iff' _ (jrCounterexampleFour_adj (i := i) (j := j))

/-- The $4$-edge-coloring of `jrCounterexampleFour` from Figure 3 (colors `0 = red`, `1 = cadmium`,
`2 = forest`, `3 = blue`, embedded in `Fin 5`). -/
def jrCounterexampleFourColoring : jrCounterexampleFour.EdgeLabeling (Fin 5) :=
  EdgeLabeling.mk (fun i j _ ↦ fig3TopColor i j) (fun i j _ ↦ fig3TopColor_symm i j)

/-- Figure 3 witness (`main.tex`, lines 257–306): `jrCounterexampleFour` with
`jrCounterexampleFourColoring` is a Construction 2.1 component for $k = 4$, and the explicit map
$0 \mapsto x (0), 1 \mapsto y (1), 2 \mapsto u (3), 3 \mapsto z (2), 4 \mapsto v (4)$ is a
rainbow copy of $B_{4,2}$ with edge colors blue (`xy`), forest (`yu`), red (`uz`), and cadmium
(`uv`). -/
theorem jrCounterexampleFour_is_jr_and_has_rainbow_B42 :
    IsJRComponent 4 jrCounterexampleFour jrCounterexampleFourColoring ∧
      ∃ f : Copy (broomGraph 4 2) jrCounterexampleFour,
        IsRainbowCopy jrCounterexampleFourColoring f := by
  let cTop : (⊤ : SimpleGraph (Fin 5)).EdgeLabeling (Fin 5) :=
    EdgeLabeling.mk (fun i j _ ↦ fig3TopColor i j) (fun i j _ ↦ fig3TopColor_symm i j)
  have hpropTop : (⊤ : SimpleGraph (Fin 5)).IsProperEdgeColoring cTop := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    exact fig3TopColor_proper v w₁ w₂ h₁ h₂ heq
  have hrangeTop : Set.range (edgeColor cTop) = Set.univ := by
    ext a
    simp only [Set.mem_univ, iff_true]
    match a with
    | ⟨0, _⟩ => exact ⟨⟨s(1, 4), by decide⟩, rfl⟩
    | ⟨1, _⟩ => exact ⟨⟨s(0, 2), by decide⟩, rfl⟩
    | ⟨2, _⟩ => exact ⟨⟨s(0, 4), by decide⟩, rfl⟩
    | ⟨3, _⟩ => exact ⟨⟨s(0, 1), by decide⟩, rfl⟩
    | ⟨4, _⟩ => exact ⟨⟨s(0, 3), by decide⟩, rfl⟩
  have hkTop : IsKEdgeColoring (⊤ : SimpleGraph (Fin 5)) 5 cTop := by
    rw [isKEdgeColoring_iff]
    refine ⟨Set.finite_range (edgeColor cTop), ?_⟩
    change (Set.range (edgeColor cTop)).ncard = 5
    rw [hrangeTop, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hJR : IsJRComponent 4 jrCounterexampleFour jrCounterexampleFourColoring := by
    refine ⟨Fintype.card_fin 5, cTop, 4, hpropTop, hkTop,
      hrangeTop ▸ Set.mem_univ (4 : Fin 5), ?_, ?_⟩
    · intro u v
      change (u ≠ v ∧ fig3TopColor u v ≠ 4) ↔ ∃ h : u ≠ v, cTop.get u v h ≠ 4
      exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, hc⟩, fun ⟨h, hc⟩ ↦ ⟨h, hc⟩⟩
    · intro _ _ _
      rfl
  refine ⟨hJR, ?_⟩
  have hpropH : jrCounterexampleFour.IsProperEdgeColoring jrCounterexampleFourColoring := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ heq
    exact fig3TopColor_proper v w₁ w₂ h₁.ne h₂.ne heq
  have hxy : jrCounterexampleFour.Adj 0 1 := by decide
  have hyu : jrCounterexampleFour.Adj 1 3 := by decide
  have huz : jrCounterexampleFour.Adj 3 2 := by decide
  have huv : jrCounterexampleFour.Adj 3 4 := by decide
  refine exists_rainbowCopy_broomGraph_two_of_handle_bristles
    hpropH (by decide : 2 ≤ 4) (by decide : (0 : Fin 5) ≠ 3) hxy hyu
    ({2, 4} : Finset (Fin 5)) (by decide) ?_ (by decide) (by decide) ?_
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact huz
    · rcases Finset.mem_singleton.1 hz with rfl
      exact huv
  · intro z hz _
    rcases Finset.mem_insert.1 hz with rfl | hz
    · change fig3TopColor 3 2 ≠ fig3TopColor 0 1
      decide
    · rcases Finset.mem_singleton.1 hz with rfl
      change fig3TopColor 3 4 ≠ fig3TopColor 0 1
      decide

end JRConstruction

end Papers.arxiv_2512_15978
