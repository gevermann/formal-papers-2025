module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Barranca, Michael D. Barrus, "A
   characterization of all graphs cospectral to the double star $P_2(1,n)$", arXiv:2506.06934,
   https://arxiv.org/abs/2506.06934v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SkewSpectrum.MatchingSachs
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Papers.arxiv_2506_06934.SachsCoefficients

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Fourth Sachs Coefficient for Bipartite Graphs

This module characterizes the fourth Sachs coefficient of any finite bipartite simple graph $G$
with $|V(G)| \ge 4$ over any commutative ring $R$ under standard Lean axioms: the coefficient of
$X^{|V(G)| - 4}$ in the adjacency characteristic polynomial of $G$ equals the number of subgraphs
of $G$ isomorphic to $2K_2$ whose vertex sets do not induce a graph isomorphic to $C_4$
(equivalently, the number of $4$-vertex matchings in `G.kMatchings 4` whose covered vertices do
not induce $C_4$).

## Main declarations

- `Papers.arxiv_2506_06934.nonC4TwoMatchings`
- `Papers.arxiv_2506_06934.nonC4TwoK2Subgraphs`
- `Papers.arxiv_2506_06934.card_nonC4TwoMatchings_eq_card_nonC4TwoK2Subgraphs`
- `Papers.arxiv_2506_06934.coeff_charpoly_card_sub_four_subgraphs_of_isBipartite`
- `Papers.arxiv_2506_06934.coeff_charpoly_card_sub_four_of_isBipartite`

## Source correspondence

- `double_star_DS.tex` (`arXiv:2506.06934v1`):
  - `\label{lem: sachs term 4 thing}` (Lemma 3.7):
    `nonC4TwoMatchings`, `nonC4TwoK2Subgraphs`,
    `card_nonC4TwoMatchings_eq_card_nonC4TwoK2Subgraphs`,
    `coeff_charpoly_card_sub_four_subgraphs_of_isBipartite`,
    `coeff_charpoly_card_sub_four_of_isBipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial Finset

/-! ### 1. Non-$C_4$ $2$-Matchings and $2K_2$ Subgraphs -/

/-- The finite set of $4$-vertex matchings ($2$-matchings) of a finite simple graph $G$ whose
covered $4$-vertex set does not induce a graph isomorphic to $C_4$. -/
noncomputable def nonC4TwoMatchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  @Finset.filter _
    (fun M ↦ IsEmpty (G.induce (M.biUnion Sym2.toFinset : Set V) ≃g cycleGraph 4))
    (Classical.decPred _) (G.kMatchings 4)

/-- Definitional expansion of `nonC4TwoMatchings`. -/
lemma nonC4TwoMatchings_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    nonC4TwoMatchings G =
      @Finset.filter _
        (fun M ↦ IsEmpty (G.induce (M.biUnion Sym2.toFinset : Set V) ≃g cycleGraph 4))
        (Classical.decPred _) (G.kMatchings 4) := by rfl

/-- Membership characterization of `nonC4TwoMatchings`. -/
@[simp, grind =]
lemma mem_nonC4TwoMatchings_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    M ∈ nonC4TwoMatchings G ↔
      G.IsKMatching 4 M ∧ IsEmpty (G.induce (M.biUnion Sym2.toFinset : Set V) ≃g cycleGraph 4) := by
  rw [nonC4TwoMatchings_def]
  simp

/-- The finite set of subgraphs of a finite simple graph $G$ isomorphic to $2K_2$ whose vertex
sets do not induce a graph isomorphic to $C_4$. -/
noncomputable def nonC4TwoK2Subgraphs {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset G.Subgraph :=
  @Finset.filter _
    (fun H : G.Subgraph ↦
      Nonempty (H.coe ≃g twoK2Graph) ∧ IsEmpty (G.induce H.verts ≃g cycleGraph 4))
    (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite G.Subgraph))

/-- Definitional expansion of `nonC4TwoK2Subgraphs`. -/
lemma nonC4TwoK2Subgraphs_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    nonC4TwoK2Subgraphs G =
      @Finset.filter _
        (fun H : G.Subgraph ↦
          Nonempty (H.coe ≃g twoK2Graph) ∧ IsEmpty (G.induce H.verts ≃g cycleGraph 4))
        (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite G.Subgraph)) := by rfl

/-- Membership characterization of `nonC4TwoK2Subgraphs`. -/
@[simp, grind =]
lemma mem_nonC4TwoK2Subgraphs_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {H : G.Subgraph} :
    H ∈ nonC4TwoK2Subgraphs G ↔
      Nonempty (H.coe ≃g twoK2Graph) ∧ IsEmpty (G.induce H.verts ≃g cycleGraph 4) := by
  rw [nonC4TwoK2Subgraphs_def]
  exact ⟨fun h ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h |>.2,
    fun h ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨@Finset.mem_univ _ (Fintype.ofFinite G.Subgraph) H, h⟩⟩

/-! ### 2. Bijection Between $4$-Vertex Matchings and $2K_2$ Subgraphs -/

private def subgraphOfMatching {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (M : Finset (Sym2 V)) (hM : ∀ e ∈ M, e ∈ G.edgeSet) : G.Subgraph where
  verts := (M.biUnion Sym2.toFinset : Set V)
  Adj a b := s(a, b) ∈ M
  adj_sub {a b} h := hM s(a, b) h
  edge_vert {a b} h :=
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s(a, b), h, by simp⟩)
  symm := ⟨fun a b h ↦ by rwa [Sym2.eq_swap]⟩

private lemma subgraphOfMatching_inj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M₁ M₂ : Finset (Sym2 V)} {h₁ : ∀ e ∈ M₁, e ∈ G.edgeSet} {h₂ : ∀ e ∈ M₂, e ∈ G.edgeSet}
    (heq : subgraphOfMatching M₁ h₁ = subgraphOfMatching M₂ h₂) : M₁ = M₂ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    have hadj := congrFun (congrFun (congrArg Subgraph.Adj heq) a) b
    simpa [subgraphOfMatching] using eq_iff_iff.mp hadj

private lemma iso_twoK2Graph_of_isKMatching_four {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsKMatching 4 M) :
    Nonempty ((subgraphOfMatching M fun _ he ↦ hM.mem_edgeSet he).coe ≃g twoK2Graph) := by
  have hcardM : #M = 2 := by have := hM.two_mul_card_eq; omega
  obtain ⟨e₁, e₂, hene, rfl⟩ := Finset.card_eq_two.mp hcardM
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : G.Adj a b := hM.mem_edgeSet (Finset.mem_insert_self s(a, b) {s(c, d)})
      have hcd : G.Adj c d :=
        hM.mem_edgeSet (Finset.mem_insert_of_mem (Finset.mem_singleton_self s(c, d)))
      have hne_ab : a ≠ b := hab.ne
      have hne_cd : c ≠ d := hcd.ne
      have hdisj : Disjoint (s(a, b).toFinset) (s(c, d).toFinset) :=
        hM.disjoint (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hene
      have hne_ac : a ≠ c := fun h ↦
        Finset.disjoint_left.mp hdisj (by simp : a ∈ s(a, b).toFinset) (by simp [h])
      have hne_ad : a ≠ d := fun h ↦
        Finset.disjoint_left.mp hdisj (by simp : a ∈ s(a, b).toFinset) (by simp [h])
      have hne_bc : b ≠ c := fun h ↦
        Finset.disjoint_left.mp hdisj (by simp : b ∈ s(a, b).toFinset) (by simp [h])
      have hne_bd : b ≠ d := fun h ↦
        Finset.disjoint_left.mp hdisj (by simp : b ∈ s(a, b).toFinset) (by simp [h])
      let H := subgraphOfMatching ({s(a, b), s(c, d)} : Finset (Sym2 V))
        (fun _ he ↦ hM.mem_edgeSet he)
      have hmemV : ∀ x : V, x ∈ H.verts ↔ x = a ∨ x = b ∨ x = c ∨ x = d := fun x ↦ by
        simp [H, subgraphOfMatching, or_assoc]
      let f : Fin 2 ⊕ Fin 2 → H.verts
        | .inl 0 => ⟨a, (hmemV a).mpr (Or.inl rfl)⟩
        | .inl 1 => ⟨b, (hmemV b).mpr (Or.inr (Or.inl rfl))⟩
        | .inr 0 => ⟨c, (hmemV c).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        | .inr 1 => ⟨d, (hmemV d).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      let g : H.verts → Fin 2 ⊕ Fin 2 := fun x ↦
        if x.1 = a then .inl 0
        else if x.1 = b then .inl 1
        else if x.1 = c then .inr 0
        else .inr 1
      refine ⟨SimpleGraph.Iso.symm
        { toFun := f
          invFun := g
          left_inv := fun u ↦ by
            rcases u with i | i <;> fin_cases i <;>
              simp [f, g, hne_ab.symm, hne_ac.symm, hne_ad.symm, hne_bc.symm, hne_bd.symm,
                hne_cd.symm]
          right_inv := fun x ↦ by
            apply Subtype.ext
            rcases (hmemV x.1).mp x.2 with h | h | h | h <;>
              simp [f, g, h, hne_ab.symm, hne_ac.symm, hne_ad.symm, hne_bc.symm, hne_bd.symm,
                hne_cd.symm]
          map_rel_iff' := fun {u v} ↦ by
            change s((f u).1, (f v).1) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V)) ↔
              twoK2Graph.Adj u v
            rcases u with i | i <;> rcases v with j | j <;>
              fin_cases i <;> fin_cases j <;>
              simp [f, hne_ab, hne_ab.symm, hne_ac, hne_ac.symm, hne_ad, hne_ad.symm,
                hne_bc, hne_bc.symm, hne_bd, hne_bd.symm, hne_cd, hne_cd.symm] }⟩

private lemma exists_isKMatching_four_of_iso_twoK2Graph {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : G.Subgraph} (hiso : Nonempty (H.coe ≃g twoK2Graph)) :
    ∃ (M : Finset (Sym2 V)) (hM : G.IsKMatching 4 M),
      subgraphOfMatching M (fun _ he ↦ hM.mem_edgeSet he) = H := by
  obtain ⟨φ⟩ := hiso
  let va := φ.symm (.inl 0)
  let vb := φ.symm (.inl 1)
  let vc := φ.symm (.inr 0)
  let vd := φ.symm (.inr 1)
  let a := va.1
  let b := vb.1
  let c := vc.1
  let d := vd.1
  have hinj : ∀ u v : Fin 2 ⊕ Fin 2, (φ.symm u).1 = (φ.symm v).1 → u = v := fun u v h ↦
    φ.symm.injective (Subtype.ext h)
  have hne_ab : a ≠ b := fun h ↦ by cases hinj (.inl 0) (.inl 1) h
  have hne_ac : a ≠ c := fun h ↦ by cases hinj (.inl 0) (.inr 0) h
  have hne_ad : a ≠ d := fun h ↦ by cases hinj (.inl 0) (.inr 1) h
  have hne_bc : b ≠ c := fun h ↦ by cases hinj (.inl 1) (.inr 0) h
  have hne_bd : b ≠ d := fun h ↦ by cases hinj (.inl 1) (.inr 1) h
  have hne_cd : c ≠ d := fun h ↦ by cases hinj (.inr 0) (.inr 1) h
  have hadj_ab : H.Adj a b := φ.symm.map_adj_iff.mpr (by decide)
  have hadj_cd : H.Adj c d := φ.symm.map_adj_iff.mpr (by decide)
  let M : Finset (Sym2 V) := {s(a, b), s(c, d)}
  have hdisj_ab_cd : Disjoint (s(a, b).toFinset) (s(c, d).toFinset) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hne_ac h
    · exact hne_ad h
    · exact hne_bc h
    · exact hne_bd h
  have hM : G.IsKMatching 4 M := by
    refine isKMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he'
      · exact H.adj_sub hadj_ab
      · rw [Finset.mem_singleton.mp he']; exact H.adj_sub hadj_cd
    · rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · exact (hne rfl).elim
      · rw [Finset.mem_singleton.mp he₂']; exact hdisj_ab_cd
      · rw [Finset.mem_singleton.mp he₁']; exact hdisj_ab_cd.symm
      · rw [Finset.mem_singleton.mp he₁', Finset.mem_singleton.mp he₂'] at hne
        exact (hne rfl).elim
    · have hbi : M.biUnion Sym2.toFinset = {a, b, c, d} := by ext x; simp [M, or_assoc]
      rw [hbi, Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac, hne_ad]),
        Finset.card_insert_of_notMem (by simp [hne_bc, hne_bd]),
        Finset.card_insert_of_notMem (by simp [hne_cd]), Finset.card_singleton]
  have hverts : (M.biUnion Sym2.toFinset : Set V) = H.verts := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_biUnion, M, Finset.mem_insert, Finset.mem_singleton,
      Sym2.mem_toFinset]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨e, rfl | rfl, hxe⟩ <;> rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact va.2
      · exact vb.2
      · exact vc.2
      · exact vd.2
    · have hcase : ∀ u : Fin 2 ⊕ Fin 2,
          u = .inl 0 ∨ u = .inl 1 ∨ u = .inr 0 ∨ u = .inr 1 := fun u ↦ by
        rcases u with i | i <;> fin_cases i <;> simp
      rcases hcase (φ ⟨x, hx⟩) with h | h | h | h
      · have hx_eq : x = a := by simpa [a, va] using congrArg Subtype.val (congrArg φ.symm h)
        exact ⟨s(a, b), Or.inl rfl, hx_eq ▸ Sym2.mem_mk_left a b⟩
      · have hx_eq : x = b := by simpa [b, vb] using congrArg Subtype.val (congrArg φ.symm h)
        exact ⟨s(a, b), Or.inl rfl, hx_eq ▸ Sym2.mem_mk_right a b⟩
      · have hx_eq : x = c := by simpa [c, vc] using congrArg Subtype.val (congrArg φ.symm h)
        exact ⟨s(c, d), Or.inr rfl, hx_eq ▸ Sym2.mem_mk_left c d⟩
      · have hx_eq : x = d := by simpa [d, vd] using congrArg Subtype.val (congrArg φ.symm h)
        exact ⟨s(c, d), Or.inr rfl, hx_eq ▸ Sym2.mem_mk_right c d⟩
  refine ⟨M, hM, Subgraph.ext hverts (funext fun x ↦ funext fun y ↦ propext ⟨?_, ?_⟩)⟩
  · intro hxy
    rcases Finset.mem_insert.mp hxy with h1 | h2
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_ab
      · exact hadj_ab.symm
    · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_cd
      · exact hadj_cd.symm
  · intro hxy
    change s(x, y) ∈ M
    have hx : x ∈ H.verts := hxy.fst_mem
    have hy : y ∈ H.verts := hxy.snd_mem
    have htw : twoK2Graph.Adj (φ ⟨x, hx⟩) (φ ⟨y, hy⟩) := φ.map_adj_iff.mpr hxy
    rcases hx_u : φ ⟨x, hx⟩ with i | i <;> rcases hy_u : φ ⟨y, hy⟩ with j | j <;>
      fin_cases i <;> fin_cases j <;> simp [hx_u, hy_u] at htw
    · have hxa : x = a := by simpa [a, va] using congrArg Subtype.val (congrArg φ.symm hx_u)
      have hyb : y = b := by simpa [b, vb] using congrArg Subtype.val (congrArg φ.symm hy_u)
      subst hxa; subst hyb; exact Finset.mem_insert_self _ _
    · have hxb : x = b := by simpa [b, vb] using congrArg Subtype.val (congrArg φ.symm hx_u)
      have hya : y = a := by simpa [a, va] using congrArg Subtype.val (congrArg φ.symm hy_u)
      subst hxb; subst hya; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
    · have hxc : x = c := by simpa [c, vc] using congrArg Subtype.val (congrArg φ.symm hx_u)
      have hyd : y = d := by simpa [d, vd] using congrArg Subtype.val (congrArg φ.symm hy_u)
      subst hxc; subst hyd; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · have hxd : x = d := by simpa [d, vd] using congrArg Subtype.val (congrArg φ.symm hx_u)
      have hyc : y = c := by simpa [c, vc] using congrArg Subtype.val (congrArg φ.symm hy_u)
      subst hxd; subst hyc
      rw [Sym2.eq_swap]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Bijection between non-$C_4$-inducing $4$-vertex matchings (`nonC4TwoMatchings G`) and
non-$C_4$-inducing $2K_2$ subgraphs (`nonC4TwoK2Subgraphs G`). -/
theorem card_nonC4TwoMatchings_eq_card_nonC4TwoK2Subgraphs {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    #(nonC4TwoMatchings G) = #(nonC4TwoK2Subgraphs G) := by
  classical
  let f : Finset (Sym2 V) → G.Subgraph := fun M ↦
    if h : ∀ e ∈ M, e ∈ G.edgeSet then subgraphOfMatching M h else ⊥
  refine Finset.card_nbij f ?_ ?_ ?_
  · intro M hM
    obtain ⟨hkm, hnoC4⟩ := mem_nonC4TwoMatchings_iff.mp hM
    have hedg : ∀ e ∈ M, e ∈ G.edgeSet := fun _ he ↦ hkm.mem_edgeSet he
    have hfM : f M = subgraphOfMatching M hedg := by simp only [f]; split_ifs; rfl
    refine Finset.mem_coe.mpr (mem_nonC4TwoK2Subgraphs_iff.mpr ?_)
    rw [hfM]
    exact ⟨iso_twoK2Graph_of_isKMatching_four hkm, hnoC4⟩
  · intro M₁ hM₁ M₂ hM₂ hEq
    have h1 : ∀ e ∈ M₁, e ∈ G.edgeSet :=
      fun _ he ↦ (mem_nonC4TwoMatchings_iff.mp hM₁).1.mem_edgeSet he
    have h2 : ∀ e ∈ M₂, e ∈ G.edgeSet :=
      fun _ he ↦ (mem_nonC4TwoMatchings_iff.mp hM₂).1.mem_edgeSet he
    rw [show f M₁ = subgraphOfMatching M₁ h1 by simp only [f]; split_ifs; rfl,
      show f M₂ = subgraphOfMatching M₂ h2 by simp only [f]; split_ifs; rfl] at hEq
    exact subgraphOfMatching_inj hEq
  · intro H hH
    obtain ⟨h2K2, hnoC4⟩ := mem_nonC4TwoK2Subgraphs_iff.mp (Finset.mem_coe.mp hH)
    obtain ⟨M, hkm, hsub⟩ := exists_isKMatching_four_of_iso_twoK2Graph h2K2
    have hedg : ∀ e ∈ M, e ∈ G.edgeSet := fun _ he ↦ hkm.mem_edgeSet he
    have hverts : (M.biUnion Sym2.toFinset : Set V) = H.verts := congrArg Subgraph.verts hsub
    refine ⟨M, Finset.mem_coe.mpr (mem_nonC4TwoMatchings_iff.mpr ⟨hkm, hverts ▸ hnoC4⟩), ?_⟩
    rw [show f M = subgraphOfMatching M hedg by simp only [f]; split_ifs; rfl]
    exact hsub

/-! ### 3. Classification of $4$-Vertex Sachs Subgraphs in Bipartite Graphs -/

private def inducedSubgraph {V : Type*} (G : SimpleGraph V) (S : Set V) : G.Subgraph where
  verts := S
  Adj a b := a ∈ S ∧ b ∈ S ∧ G.Adj a b
  adj_sub h := h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩

private def inducedSubgraphCoeIso {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (inducedSubgraph G S).coe ≃g G.induce S where
  toEquiv := Equiv.refl S
  map_rel_iff' {x y} := ⟨fun h ↦ ⟨x.2, y.2, h⟩, fun h ↦ h.2.2⟩

private lemma isSachsSubgraph_four_of_iso_cycleFour {V : Type*}
    {G : SimpleGraph V} {H : G.Subgraph} (hiso : Nonempty (H.coe ≃g cycleGraph 4)) :
    IsSachsSubgraph G 4 H ∧ componentCount H.coe = 1 ∧ cycleCount H.coe = 1 := by
  classical
  obtain ⟨φ⟩ := hiso
  let _ : Fintype H.verts := Fintype.ofEquiv _ φ.toEquiv.symm
  let _ : Fintype H.coe.ConnectedComponent := Fintype.ofFinite H.coe.ConnectedComponent
  have hcard : H.verts.ncard = 4 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr φ.toEquiv,
      Fintype.card_fin]
  have hpre : H.coe.Preconnected := fun x y ↦ by
    obtain ⟨p⟩ := preconnected_cycleGraph (φ x) (φ y)
    simpa using (p.map φ.symm.toHom).reachable
  have hall : ∀ (C : H.coe.ConnectedComponent) (z : H.verts), z ∈ C.supp := fun C z ↦ by
    obtain ⟨w, hw⟩ := C.nonempty_supp
    exact (ConnectedComponent.mem_supp_iff _ _).mpr
      ((ConnectedComponent.eq.mpr (hpre z w)).trans hw)
  have hcc1 : componentCount H.coe = 1 := by
    rw [componentCount_eq_fintypeCard, Fintype.card_eq_one_iff]
    refine ⟨H.coe.connectedComponentMk (φ.symm 0), fun C ↦ ?_⟩
    obtain ⟨w, hw⟩ := C.nonempty_supp
    exact hw.symm.trans (ConnectedComponent.eq.mpr (hpre w (φ.symm 0)))
  have hcyc1 : cycleCount H.coe = 1 := by
    rw [iso_cycleCount_eq φ, cycleCount_cycleGraph_of_three_le (by omega)]
  refine ⟨⟨hcard, fun C ↦ Or.inl ⟨4, by omega, ⟨?_⟩⟩⟩, hcc1, hcyc1⟩
  let e : C.supp ≃ H.verts :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hall C z⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact { toEquiv := e.trans φ.toEquiv
          map_rel_iff' := fun {x y} ↦ φ.map_rel_iff' }

private lemma isSachsSubgraph_four_of_iso_twoK2Graph {V : Type*}
    {G : SimpleGraph V} {H : G.Subgraph} (hiso : Nonempty (H.coe ≃g twoK2Graph)) :
    IsSachsSubgraph G 4 H ∧ componentCount H.coe = 2 ∧ cycleCount H.coe = 0 := by
  classical
  obtain ⟨φ⟩ := hiso
  let _ : Fintype H.verts := Fintype.ofEquiv _ φ.toEquiv.symm
  let _ : Fintype H.coe.ConnectedComponent := Fintype.ofFinite H.coe.ConnectedComponent
  have hcard : H.verts.ncard = 4 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr φ.toEquiv,
      Fintype.card_sum, Fintype.card_fin]
  have hreach_twoK2 : ∀ u v : Fin 2 ⊕ Fin 2, twoK2Graph.Reachable u v ↔
      (u.isLeft = v.isLeft) := by
    intro u v
    refine ⟨fun hr ↦ ?_, fun hlr ↦ ?_⟩
    · obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | @cons x y z hadj _ ih =>
        rw [← ih]
        rcases x with i | i <;> rcases y with j | j <;> simp at hadj ⊢
    · rcases u with i | i <;> rcases v with j | j <;> simp at hlr
      · by_cases hij : i = j
        · subst hij; exact Reachable.refl _
        · exact (twoK2Graph_adj_inl.mpr hij).reachable
      · by_cases hij : i = j
        · subst hij; exact Reachable.refl _
        · exact (twoK2Graph_adj_inr.mpr hij).reachable
  have hreach : ∀ x y : H.verts, H.coe.Reachable x y ↔ (φ x).isLeft = (φ y).isLeft := fun x y ↦ by
    rw [← hreach_twoK2 (φ x) (φ y)]
    exact ⟨fun ⟨p⟩ ↦ ⟨p.map φ.toHom⟩, fun ⟨p⟩ ↦ by simpa using (p.map φ.symm.toHom).reachable⟩
  let C₀ := H.coe.connectedComponentMk (φ.symm (.inl 0))
  let C₁ := H.coe.connectedComponentMk (φ.symm (.inr 0))
  have hneC : C₀ ≠ C₁ := fun h ↦ by
    have hr := (hreach _ _).mp (ConnectedComponent.eq.mp h)
    simp at hr
  have hC_cases : ∀ C : H.coe.ConnectedComponent, C = C₀ ∨ C = C₁ := by
    refine ConnectedComponent.ind fun x ↦ ?_
    rcases hx : φ x with i | i
    · left; exact ConnectedComponent.eq.mpr ((hreach x (φ.symm (.inl 0))).mpr (by simp [hx]))
    · right; exact ConnectedComponent.eq.mpr ((hreach x (φ.symm (.inr 0))).mpr (by simp [hx]))
  have hcc2 : componentCount H.coe = 2 := by
    rw [componentCount_eq_fintypeCard, ← Finset.card_univ,
      show (Finset.univ : Finset H.coe.ConnectedComponent) = {C₀, C₁} by
        ext C; simp [hC_cases C],
      Finset.card_pair hneC]
  have mkIso : ∀ (u₀ u₁ : Fin 2 ⊕ Fin 2), twoK2Graph.Adj u₀ u₁ →
      (∀ w : Fin 2 ⊕ Fin 2, w.isLeft = u₀.isLeft → w = u₀ ∨ w = u₁) →
      Nonempty (H.coe.induce (H.coe.connectedComponentMk (φ.symm u₀)).supp ≃g
        (⊤ : SimpleGraph (Fin 2))) := fun u₀ u₁ hadj_u hpair_u ↦ by
    let C := H.coe.connectedComponentMk (φ.symm u₀)
    have h1 : φ.symm u₁ ∈ C.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.eq.mpr ((hreach _ _).mpr
          (by simpa using (hreach_twoK2 u₁ u₀).mp hadj_u.symm.reachable)))
    have hadj : (H.coe.induce C.supp).Adj ⟨φ.symm u₀, rfl⟩ ⟨φ.symm u₁, h1⟩ :=
      φ.symm.map_adj_iff.mpr hadj_u
    refine ⟨twoVertGraphIsoTop hadj fun z ↦ ?_⟩
    have hlr : (φ z.1).isLeft = u₀.isLeft := by
      simpa using (hreach z.1 (φ.symm u₀)).mp (ConnectedComponent.eq.mp z.2)
    rcases hpair_u (φ z.1) hlr with h | h
    · left; exact Subtype.ext (φ.injective (by simp [h]))
    · right; exact Subtype.ext (φ.injective (by simp [h]))
  have hK2 : ∀ C : H.coe.ConnectedComponent,
      Nonempty (H.coe.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2))) := fun C ↦ by
    rcases hC_cases C with rfl | rfl
    · exact mkIso (.inl 0) (.inl 1) (by decide) fun w hw ↦ by
        rcases w with i | i <;> [fin_cases i <;> simp; simp at hw]
    · exact mkIso (.inr 0) (.inr 1) (by decide) fun w hw ↦ by
        rcases w with i | i <;> [simp at hw; fin_cases i <;> simp]
  have hcyc0 : cycleCount H.coe = 0 := by
    rw [cycleCount_eq_sum_connectedComponent H.coe]
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    obtain ⟨ψ⟩ := hK2 C
    exact cycleCount_of_card_le_two _ (by rw [Fintype.card_congr ψ.toEquiv, Fintype.card_fin])
  exact ⟨⟨hcard, fun C ↦ Or.inr (hK2 C)⟩, hcc2, hcyc0⟩

private lemma cases_isSachsSubgraph_four_of_isBipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {H : G.Subgraph} (hH : IsSachsSubgraph G 4 H) :
    Nonempty (H.coe ≃g cycleGraph 4) ∨ Nonempty (H.coe ≃g twoK2Graph) := by
  classical
  let _ : Fintype H.verts := Fintype.ofFinite H.verts
  let _ : Fintype H.coe.ConnectedComponent := Fintype.ofFinite H.coe.ConnectedComponent
  have hcardH : Fintype.card H.verts = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hH.1]
  obtain ⟨cG⟩ := hG
  let cBool : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv cG
  have hcomp_cases : ∀ C : H.coe.ConnectedComponent,
      Nonempty (H.coe.induce C.supp ≃g cycleGraph 4) ∨
        Nonempty (H.coe.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2))) := fun C ↦ by
    cases hH.2 C with
    | inl hcyc =>
      obtain ⟨m, hm, ⟨φ⟩⟩ := hcyc
      have hle : m ≤ 4 := by
        have := Fintype.card_subtype_le (p := fun x : H.verts ↦ x ∈ C.supp)
        rwa [Fintype.card_congr φ.toEquiv, Fintype.card_fin, hcardH] at this
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      let hom : cycleGraph (k + 3) →g G :=
        H.hom.comp ((Embedding.induce C.supp).toHom.comp φ.symm.toHom)
      let cCyc : (cycleGraph (k + 3)).Coloring Bool := cBool.comp hom
      have hev : Even (k + 3) := by
        simpa using (cCyc.even_length_iff_congr (cycleGraph.cycle k)).mpr Iff.rfl
      have hm4 : k + 3 = 4 := by obtain ⟨r, hr⟩ := hev; omega
      exact Or.inl ⟨hm4 ▸ φ⟩
    | inr htop => exact Or.inr htop
  by_cases hex : ∃ C : H.coe.ConnectedComponent, Nonempty (H.coe.induce C.supp ≃g cycleGraph 4)
  · left
    obtain ⟨C₀, ⟨φ⟩⟩ := hex
    have hsupp_univ : (C₀.supp : Set H.verts) = Set.univ := by
      have hf : C₀.supp.toFinset = Finset.univ := Finset.eq_univ_of_card _ <| by
        rw [Set.toFinset_card, Fintype.card_congr φ.toEquiv, Fintype.card_fin, hcardH]
      ext z; simpa using Finset.ext_iff.mp hf z
    let e : H.verts ≃ C₀.supp :=
      { toFun := fun z ↦ ⟨z, hsupp_univ ▸ Set.mem_univ z⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨{ toEquiv := e.trans φ.toEquiv
             map_rel_iff' := fun {x y} ↦ φ.map_rel_iff' }⟩
  · right
    have hallK2 : ∀ C : H.coe.ConnectedComponent,
        Nonempty (H.coe.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2))) :=
      fun C ↦ (hcomp_cases C).resolve_left fun h ↦ hex ⟨C, h⟩
    have hsum : 4 = ∑ C : H.coe.ConnectedComponent, Fintype.card C.supp := by
      rw [← hcardH, Fintype.card_congr H.coe.verticesEquivSigmaConnectedComponent,
        Fintype.card_sigma]
      exact Finset.sum_congr rfl fun C _ ↦ Fintype.card_congr (Equiv.refl _)
    have hcard_each : ∀ C : H.coe.ConnectedComponent, Fintype.card C.supp = 2 := fun C ↦ by
      obtain ⟨φ⟩ := hallK2 C
      rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
    have hcc2 : Fintype.card H.coe.ConnectedComponent = 2 := by
      simp_rw [hcard_each] at hsum
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
      omega
    obtain ⟨C₀, C₁, hneC, hunivC⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hcc2)
    obtain ⟨φ₀⟩ := hallK2 C₀
    obtain ⟨φ₁⟩ := hallK2 C₁
    let f : Fin 2 ⊕ Fin 2 → H.verts
      | .inl i => (φ₀.symm i).1
      | .inr i => (φ₁.symm i).1
    let g : H.verts → Fin 2 ⊕ Fin 2 := fun x ↦
      if hx : H.coe.connectedComponentMk x = C₀ then .inl (φ₀ ⟨x, hx⟩)
      else .inr (φ₁ ⟨x, by
        have hm : H.coe.connectedComponentMk x ∈ ({C₀, C₁} : Finset _) :=
          hunivC ▸ Finset.mem_univ _
        rcases Finset.mem_insert.mp hm with h0 | h1
        · exact (hx h0).elim
        · exact Finset.mem_singleton.mp h1⟩)
    have hnot_adj_C : ∀ (x : C₀.supp) (y : C₁.supp), ¬ H.coe.Adj x.1 y.1 := fun x y hadj ↦
      hneC (x.2.symm.trans ((ConnectedComponent.eq.mpr hadj.reachable).trans y.2))
    refine ⟨SimpleGraph.Iso.symm
      { toFun := f
        invFun := g
        left_inv := fun u ↦ by
          rcases u with i | i
          · have h0 : H.coe.connectedComponentMk (φ₀.symm i).1 = C₀ := (φ₀.symm i).2
            simp only [f, g, h0, ↓reduceDIte, Sum.inl.injEq]
            exact φ₀.apply_symm_apply i
          · have h1 : H.coe.connectedComponentMk (φ₁.symm i).1 = C₁ := (φ₁.symm i).2
            have hne1 : H.coe.connectedComponentMk (φ₁.symm i).1 ≠ C₀ := by
              rw [h1]; exact hneC.symm
            simp only [f, g, hne1, ↓reduceDIte, Sum.inr.injEq]
            exact φ₁.apply_symm_apply i
        right_inv := fun x ↦ by
          by_cases hx : H.coe.connectedComponentMk x = C₀
          · simp [f, g, hx]
          · simp [f, g, hx]
        map_rel_iff' := fun {u v} ↦ by
          rcases u with i | i <;> rcases v with j | j
          · simp only [f, twoK2Graph_adj_inl]
            exact φ₀.symm.map_adj_iff
          · simp only [f, not_twoK2Graph_adj_inl_inr, iff_false]
            exact hnot_adj_C (φ₀.symm i) (φ₁.symm j)
          · simp only [f, not_twoK2Graph_adj_inr_inl, iff_false]
            exact fun h ↦ hnot_adj_C (φ₀.symm j) (φ₁.symm i) h.symm
          · simp only [f, twoK2Graph_adj_inr]
            exact φ₁.symm.map_adj_iff }⟩

private lemma eq_inducedSubgraph_of_iso_cycleFour_of_isBipartite {V : Type*}
    {G : SimpleGraph V} (hG : G.IsBipartite) {H : G.Subgraph}
    (φ : H.coe ≃g cycleGraph 4) :
    H = inducedSubgraph G H.verts := by
  obtain ⟨cG⟩ := hG
  let c : (cycleGraph 4).Coloring (Fin 2) := cG.comp (H.hom.comp φ.symm.toHom)
  have hc01 : c 0 ≠ c 1 := c.valid (by decide : (cycleGraph 4).Adj 0 1)
  have hc12 : c 1 ≠ c 2 := c.valid (by decide : (cycleGraph 4).Adj 1 2)
  have hc23 : c 2 ≠ c 3 := c.valid (by decide : (cycleGraph 4).Adj 2 3)
  have hc02 : c 0 = c 2 := by
    have h0 := (c 0).2; have h1 := (c 1).2; have h2 := (c 2).2
    ext; omega
  have hc13 : c 1 = c 3 := by
    have h1 := (c 1).2; have h2 := (c 2).2; have h3 := (c 3).2
    ext; omega
  refine Subgraph.ext rfl (funext fun a ↦ funext fun b ↦ propext ⟨?_, ?_⟩)
  · exact fun hab ↦ ⟨hab.fst_mem, hab.snd_mem, H.adj_sub hab⟩
  · rintro ⟨ha, hb, hadjG⟩
    have hc_ne : c (φ ⟨a, ha⟩) ≠ c (φ ⟨b, hb⟩) := by
      simpa [c] using cG.valid hadjG
    have hadjC4 : (cycleGraph 4).Adj (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) := by
      rcases h1 : φ ⟨a, ha⟩ with ⟨i, hi⟩
      rcases h2 : φ ⟨b, hb⟩ with ⟨j, hj⟩
      have hi' : (⟨i, hi⟩ : Fin 4) = 0 ∨ (⟨i, hi⟩ : Fin 4) = 1 ∨
          (⟨i, hi⟩ : Fin 4) = 2 ∨ (⟨i, hi⟩ : Fin 4) = 3 := by omega
      have hj' : (⟨j, hj⟩ : Fin 4) = 0 ∨ (⟨j, hj⟩ : Fin 4) = 1 ∨
          (⟨j, hj⟩ : Fin 4) = 2 ∨ (⟨j, hj⟩ : Fin 4) = 3 := by omega
      rw [h1, h2] at hc_ne
      rcases hi' with h_i | h_i | h_i | h_i <;> rcases hj' with h_j | h_j | h_j | h_j <;>
        rw [h_i, h_j] at hc_ne ⊢
      all_goals first | decide | exact (hc_ne rfl).elim | exact (hc_ne hc02).elim |
        exact (hc_ne hc02.symm).elim | exact (hc_ne hc13).elim | exact (hc_ne hc13.symm).elim
    exact φ.map_adj_iff.mp hadjC4

private lemma twoK2_subgraphs_on_cycleFour_fiber {V : Type*}
    {G : SimpleGraph V} {S : Finset V} (ψ : G.induce (S : Set V) ≃g cycleGraph 4) :
    ∃ H₁ H₂ : G.Subgraph,
      H₁ ≠ H₂ ∧
      Nonempty (H₁.coe ≃g twoK2Graph) ∧ Nonempty (H₂.coe ≃g twoK2Graph) ∧
      H₁.verts = (S : Set V) ∧ H₂.verts = (S : Set V) ∧
      ∀ H : G.Subgraph, H.verts = (S : Set V) → Nonempty (H.coe ≃g twoK2Graph) →
        H = H₁ ∨ H = H₂ := by
  classical
  let v : Fin 4 → V := fun i ↦ (ψ.symm i).1
  have hv_mem : ∀ i : Fin 4, v i ∈ S := fun i ↦ (ψ.symm i).2
  have hv_inj : Function.Injective v := fun i j h ↦ ψ.symm.injective (Subtype.ext h)
  have hadj_v : ∀ i j : Fin 4, G.Adj (v i) (v j) ↔ (cycleGraph 4).Adj i j :=
    fun i j ↦ ψ.symm.map_adj_iff
  have hv_surj : ∀ x ∈ S, ∃ i : Fin 4, v i = x := fun x hx ↦
    ⟨ψ ⟨x, hx⟩, congrArg Subtype.val (ψ.symm_apply_apply ⟨x, hx⟩)⟩
  have hcardS : #S = 4 := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_congr ψ.toEquiv, Fintype.card_fin]
  have mkPair : ∀ a b c d : Fin 4,
      (cycleGraph 4).Adj a b → (cycleGraph 4).Adj c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d) →
      G.IsKMatching 4 ({s(v a, v b), s(v c, v d)} : Finset (Sym2 V)) ∧
        (({s(v a, v b), s(v c, v d)} : Finset (Sym2 V)).biUnion Sym2.toFinset : Set V) = S := by
    intro a b c d hab hcd hac had hbc hbd hcov
    have hbi : ({s(v a, v b), s(v c, v d)} : Finset (Sym2 V)).biUnion Sym2.toFinset = S := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_toFinset]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨e, rfl | rfl, hxe⟩ <;> rcases Sym2.mem_iff.mp hxe with rfl | rfl <;>
          exact hv_mem _
      · obtain ⟨i, rfl⟩ := hv_surj x hx
        rcases hcov i with hi | hi | hi | hi <;> rw [hi]
        · exact ⟨s(v a, v b), Or.inl rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(v a, v b), Or.inl rfl, Sym2.mem_mk_right _ _⟩
        · exact ⟨s(v c, v d), Or.inr rfl, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(v c, v d), Or.inr rfl, Sym2.mem_mk_right _ _⟩
    have hdj : Disjoint (s(v a, v b).toFinset) (s(v c, v d).toFinset) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hac (hv_inj h)
      · exact had (hv_inj h)
      · exact hbc (hv_inj h)
      · exact hbd (hv_inj h)
    refine ⟨isKMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, by rw [hbi, hcardS]⟩,
      congrArg (fun t : Finset V ↦ (t : Set V)) hbi⟩
    · rcases Finset.mem_insert.mp he with rfl | he'
      · exact (hadj_v a b).mpr hab
      · rw [Finset.mem_singleton.mp he']; exact (hadj_v c d).mpr hcd
    · rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · exact (hne rfl).elim
      · rw [Finset.mem_singleton.mp he₂']; exact hdj
      · rw [Finset.mem_singleton.mp he₁']; exact hdj.symm
      · rw [Finset.mem_singleton.mp he₁', Finset.mem_singleton.mp he₂'] at hne
        exact (hne rfl).elim
  let M₁ : Finset (Sym2 V) := {s(v 0, v 1), s(v 2, v 3)}
  let M₂ : Finset (Sym2 V) := {s(v 1, v 2), s(v 3, v 0)}
  have h1 := mkPair 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i ↦ by fin_cases i <;> simp)
  have h2 := mkPair 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i ↦ by fin_cases i <;> simp)
  let H₁ := subgraphOfMatching M₁ (fun _ he ↦ h1.1.mem_edgeSet he)
  let H₂ := subgraphOfMatching M₂ (fun _ he ↦ h2.1.mem_edgeSet he)
  have hneH : H₁ ≠ H₂ := fun hEq ↦ by
    have hM := subgraphOfMatching_inj hEq
    have hmem : s(v 0, v 1) ∈ M₂ := hM ▸ Finset.mem_insert_self _ _
    simp only [M₂, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
    rcases hmem with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩) <;>
      have := hv_inj h <;> cases this
  refine ⟨H₁, H₂, hneH, iso_twoK2Graph_of_isKMatching_four h1.1,
    iso_twoK2Graph_of_isKMatching_four h2.1, h1.2, h2.2, fun H hHS h2K2 ↦ ?_⟩
  obtain ⟨M, hkm, rfl⟩ := exists_isKMatching_four_of_iso_twoK2Graph h2K2
  have hcardM : #M = 2 := by have := hkm.two_mul_card_eq; omega
  obtain ⟨e₁, e₂, hene, hMeq⟩ := Finset.card_eq_two.mp hcardM
  have hedge_form : ∀ e ∈ M,
      e = s(v 0, v 1) ∨ e = s(v 1, v 2) ∨ e = s(v 2, v 3) ∨ e = s(v 3, v 0) := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      have hxS : x ∈ S := by
        rw [← Finset.mem_coe, ← hHS]
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s(x, y), he, by simp⟩)
      have hyS : y ∈ S := by
        rw [← Finset.mem_coe, ← hHS]
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s(x, y), he, by simp⟩)
      obtain ⟨i, rfl⟩ := hv_surj x hxS
      obtain ⟨j, rfl⟩ := hv_surj y hyS
      have hadj : (cycleGraph 4).Adj i j := (hadj_v i j).mp (hkm.mem_edgeSet he)
      have hij : (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) ∨
          (i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0 ∨ i = 0 ∧ j = 3) :=
        (by decide : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
          (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) ∨
          (a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0 ∨ a = 0 ∧ b = 3)) i j hadj
      rcases hij with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
  have he₁_mem : e₁ ∈ M := hMeq ▸ Finset.mem_insert_self _ _
  have he₂_mem : e₂ ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hdisj := hkm.disjoint he₁_mem he₂_mem hene
  have hnd : ∀ {a b : Sym2 V} (x : V), x ∈ a → x ∈ b → Disjoint a.toFinset b.toFinset → False :=
    fun x ha hb hd ↦
      Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr ha) (Sym2.mem_toFinset.mpr hb)
  have hM_eq_or : M = M₁ ∨ M = M₂ := by
    rcases hedge_form e₁ he₁_mem with rfl | rfl | rfl | rfl <;>
      rcases hedge_form e₂ he₂_mem with rfl | rfl | rfl | rfl
    · exact (hene rfl).elim
    · exact (hnd (v 1) (by simp) (by simp) hdisj).elim
    · exact Or.inl hMeq
    · exact (hnd (v 0) (by simp) (by simp) hdisj).elim
    · exact (hnd (v 1) (by simp) (by simp) hdisj).elim
    · exact (hene rfl).elim
    · exact (hnd (v 2) (by simp) (by simp) hdisj).elim
    · exact Or.inr hMeq
    · exact Or.inl (hMeq.trans (Finset.pair_comm _ _))
    · exact (hnd (v 2) (by simp) (by simp) hdisj).elim
    · exact (hene rfl).elim
    · exact (hnd (v 3) (by simp) (by simp) hdisj).elim
    · exact (hnd (v 0) (by simp) (by simp) hdisj).elim
    · exact Or.inr (hMeq.trans (Finset.pair_comm _ _))
    · exact (hnd (v 3) (by simp) (by simp) hdisj).elim
    · exact (hene rfl).elim
  rcases hM_eq_or with rfl | rfl
  · left; exact Subgraph.ext rfl rfl
  · right; exact Subgraph.ext rfl rfl

/-! ### 4. Fourth Sachs Coefficient for Bipartite Graphs -/

/-- Subgraph formulation of the fourth Sachs coefficient for bipartite graphs: if $G$ is a finite
bipartite simple graph with $|V(G)| \ge 4$ and $R$ is any commutative ring, then the coefficient of
$X^{|V(G)| - 4}$ in the adjacency characteristic polynomial of $G$ equals the number of subgraphs
of $G$ isomorphic to $2K_2$ whose vertex sets do not induce a graph isomorphic to $C_4$. -/
theorem coeff_charpoly_card_sub_four_subgraphs_of_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R]
    (hG : G.IsBipartite) (hcard : 4 ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - 4) =
      ((nonC4TwoK2Subgraphs G).card : R) := by
  classical
  rw [coeff_charpoly_adjMatrix_sachs G R hcard]
  let P4 : Finset (Finset V) := Finset.powersetCard 4 (Finset.univ : Finset V)
  let vertsFin : G.Subgraph → Finset V := fun H ↦ H.verts.toFinset
  have hmaps_sachs : ∀ H ∈ sachsSubgraphs G 4, vertsFin H ∈ P4 := fun H hH ↦ by
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      (mem_sachsSubgraphs_iff.mp hH).1]
  have hmaps_nonC4 : ∀ H ∈ nonC4TwoK2Subgraphs G, vertsFin H ∈ P4 := fun H hH ↦ by
    have h2K2 := (mem_nonC4TwoK2Subgraphs_iff.mp hH).1
    exact hmaps_sachs H (mem_sachsSubgraphs_iff.mpr
      (isSachsSubgraph_four_of_iso_twoK2Graph h2K2).1)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_sachs]
  have hcard_rhs : ((nonC4TwoK2Subgraphs G).card : R) =
      ∑ S ∈ P4, ∑ _H ∈ (nonC4TwoK2Subgraphs G).filter (fun H ↦ vertsFin H = S), (1 : R) := by
    rw [Finset.sum_fiberwise_of_maps_to hmaps_nonC4, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard_rhs]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hC4 : Nonempty (G.induce (S : Set V) ≃g cycleGraph 4)
  · obtain ⟨ψ⟩ := hC4
    have hrhs_empty : (nonC4TwoK2Subgraphs G).filter (fun H ↦ vertsFin H = S) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro H hH
      obtain ⟨hmem, hvf⟩ := Finset.mem_filter.mp hH
      have hvs : H.verts = (S : Set V) := by
        simpa [vertsFin] using congrArg (fun t : Finset V ↦ (t : Set V)) hvf
      exact (mem_nonC4TwoK2Subgraphs_iff.mp hmem).2.false (hvs ▸ ψ)
    rw [hrhs_empty, Finset.sum_empty]
    let H₀ := inducedSubgraph G (S : Set V)
    have hH₀_iso : Nonempty (H₀.coe ≃g cycleGraph 4) :=
      ⟨(inducedSubgraphCoeIso G (S : Set V)).trans ψ⟩
    have hH₀_info := isSachsSubgraph_four_of_iso_cycleFour hH₀_iso
    obtain ⟨H₁, H₂, hne12, h1_iso, h2_iso, h1_verts, h2_verts, h2K2_all⟩ :=
      twoK2_subgraphs_on_cycleFour_fiber ψ
    have hH₁_info := isSachsSubgraph_four_of_iso_twoK2Graph h1_iso
    have hH₂_info := isSachsSubgraph_four_of_iso_twoK2Graph h2_iso
    have hne01 : H₀ ≠ H₁ := fun h ↦ by
      have := congrArg (fun K : G.Subgraph ↦ cycleCount K.coe) h
      rw [hH₀_info.2.2, hH₁_info.2.2] at this
      exact Nat.one_ne_zero this
    have hne02 : H₀ ≠ H₂ := fun h ↦ by
      have := congrArg (fun K : G.Subgraph ↦ cycleCount K.coe) h
      rw [hH₀_info.2.2, hH₂_info.2.2] at this
      exact Nat.one_ne_zero this
    have hfib : (sachsSubgraphs G 4).filter (fun H ↦ vertsFin H = S) = {H₀, H₁, H₂} := by
      ext H
      simp only [Finset.mem_filter, mem_sachsSubgraphs_iff, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hHs, hvf⟩ ↦ ?_, ?_⟩
      · have hvs : H.verts = (S : Set V) := by
          simpa [vertsFin] using congrArg (fun t : Finset V ↦ (t : Set V)) hvf
        rcases cases_isSachsSubgraph_four_of_isBipartite hG hHs with hC4H | h2K2
        · obtain ⟨φ⟩ := hC4H
          left
          rw [eq_inducedSubgraph_of_iso_cycleFour_of_isBipartite hG φ, hvs]
        · right
          exact h2K2_all H hvs h2K2
      · rintro (rfl | rfl | rfl)
        · exact ⟨hH₀_info.1, by simp [vertsFin, H₀, inducedSubgraph]⟩
        · exact ⟨hH₁_info.1, by simp [vertsFin, h1_verts]⟩
        · exact ⟨hH₂_info.1, by simp [vertsFin, h2_verts]⟩
    rw [hfib, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton,
      hH₀_info.2.1, hH₀_info.2.2, hH₁_info.2.1, hH₁_info.2.2, hH₂_info.2.1, hH₂_info.2.2]
    ring
  · have hnoC4 : IsEmpty (G.induce (S : Set V) ≃g cycleGraph 4) := not_nonempty_iff.mp hC4
    have hfib_eq : (sachsSubgraphs G 4).filter (fun H ↦ vertsFin H = S) =
        (nonC4TwoK2Subgraphs G).filter (fun H ↦ vertsFin H = S) := by
      ext H
      simp only [Finset.mem_filter, mem_sachsSubgraphs_iff, mem_nonC4TwoK2Subgraphs_iff]
      refine ⟨fun ⟨hHs, hvf⟩ ↦ ?_, fun ⟨⟨h2K2, _⟩, hvf⟩ ↦
        ⟨(isSachsSubgraph_four_of_iso_twoK2Graph h2K2).1, hvf⟩⟩
      have hvs : H.verts = (S : Set V) := by
        simpa [vertsFin] using congrArg (fun t : Finset V ↦ (t : Set V)) hvf
      rcases cases_isSachsSubgraph_four_of_isBipartite hG hHs with hC4H | h2K2
      · obtain ⟨φ⟩ := hC4H
        have hH_eq := eq_inducedSubgraph_of_iso_cycleFour_of_isBipartite hG φ
        have hHK : H = inducedSubgraph G (S : Set V) := by rw [hH_eq, hvs]
        have hψ : G.induce (S : Set V) ≃g cycleGraph 4 :=
          (inducedSubgraphCoeIso G (S : Set V)).symm.trans (hHK ▸ φ)
        exact (hnoC4.false hψ).elim
      · exact ⟨⟨h2K2, hvs.symm ▸ hnoC4⟩, hvf⟩
    rw [hfib_eq]
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    have h2K2 := (mem_nonC4TwoK2Subgraphs_iff.mp (Finset.mem_filter.mp hH).1).1
    have hinfo := isSachsSubgraph_four_of_iso_twoK2Graph h2K2
    rw [hinfo.2.1, hinfo.2.2]
    norm_num

/-- Matching formulation of the fourth Sachs coefficient for bipartite graphs: if $G$ is a finite
bipartite simple graph with $|V(G)| \ge 4$ and $R$ is any commutative ring, then the coefficient of
$X^{|V(G)| - 4}$ in the adjacency characteristic polynomial of $G$ equals `#(nonC4TwoMatchings G)`,
the number of $4$-vertex matchings in `G.kMatchings 4` whose covered vertices do not induce
$C_4$. -/
theorem coeff_charpoly_card_sub_four_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R]
    (hG : G.IsBipartite) (hcard : 4 ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - 4) =
      ((nonC4TwoMatchings G).card : R) := by
  rw [coeff_charpoly_card_sub_four_subgraphs_of_isBipartite G R hG hcard,
    card_nonC4TwoMatchings_eq_card_nonC4TwoK2Subgraphs]

end Papers.arxiv_2506_06934
