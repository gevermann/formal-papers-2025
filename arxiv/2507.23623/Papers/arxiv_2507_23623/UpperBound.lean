module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Simona Boyadzhiyska, Matías
   Pavez-Signé, "Ramsey numbers for 1-degenerate 3-graphs", arXiv:2507.23623,
   https://arxiv.org/abs/2507.23623. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23623.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Asymmetric Two-Colour Ramsey Upper Bound for Generalised Hedgehogs

This module formalizes Lemma 4 (`lem:onlyone`) and Theorem 2 (`thm:genheg-ub`) from Section 1–2
of Allen, Boyadzhiyska, and Pavez-Signé (`arXiv:2507.23623`), proving under standard Lean axioms
that two-colour Ramsey numbers of `n`-vertex `3`-uniform generalised hedgehogs satisfy
`R(H, H') ≤ 10 * n ^ (3 / 2 : ℝ)` for all `n ≥ 1`.

1. **Pair-codegree counting and sparse-pair lemma** (`colorTripleCount`, `sparseColorPairs`,
   `exists_few_red_or_blue_pairs`, Lemma 4 / `lem:onlyone`): around any vertex `u` of a
   `2`-coloured complete `3`-uniform hypergraph on at least `d_r + d_b + 1` vertices, either fewer
   than `2 * d_b` pairs `uv` lie in fewer than `d_r` red triples, or fewer than `2 * d_r` pairs
   `uv` lie in fewer than `d_b` blue triples.
2. **Asymmetric Ramsey upper bound** (`colorSparseGraph`, `bodyShadowGraph`,
   `exists_generalisedHedgehog_ramsey_upper_bound`, Theorem 2 / `thm:genheg-ub`): in any
   `2`-colouring of the `3`-subsets of `Fin N` with `N = ⌊10 * n ^ (3 / 2 : ℝ)⌋₊`, at least `N / 2`
   vertices have low sparse-pair degree in one of the two colours; embedding the body of a
   generalised hedgehog into this majority set along a degeneracy ordering of its `2`-shadow graph
   and extending greedily to the spikes yields `R(H, H') ≤ 10 * n ^ (3 / 2 : ℝ)`.

## Main declarations

- `Papers.arxiv_2507_23623.colorTripleCount`, `sparseColorPairs`: pair-codegree count and
  sparse-pair neighbourhood in a `2`-coloured complete `3`-uniform hypergraph.
- `Papers.arxiv_2507_23623.exists_few_red_or_blue_pairs`: degree-pair dichotomy around any
  vertex (Lemma 4 / `lem:onlyone`).
- `Papers.arxiv_2507_23623.colorSparseGraph`, `bodyShadowGraph`: auxiliary sparse-pair graph on
  the host and body `2`-shadow graph of a `3`-uniform hypergraph.
- `Papers.arxiv_2507_23623.exists_generalisedHedgehog_ramsey_upper_bound`: asymmetric `O(n^{3/2})`
  Ramsey upper bound for `3`-uniform generalised hedgehogs (Theorem 2 / `thm:genheg-ub`).

## Source correspondence

- `main.tex`:
  - Lines 293–296: `exists_generalisedHedgehog_ramsey_upper_bound`.
  - Lines 384–391: `colorTripleCount`, `sparseColorPairs`,
    `exists_few_red_or_blue_pairs`.
  - Lines 395–403 (Proof of `thm:genheg-ub`): `colorSparseGraph`, `bodyShadowGraph`,
    `exists_generalisedHedgehog_ramsey_upper_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_23623

open Finset TauCeti

/-! ### 1. Pair-codegree counting and the sparse-pair dichotomy -/

section SparsePairs

private lemma card_filter_add_card_filter_not {α : Type*}
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #(s.filter p) + #(s.filter fun x ↦ ¬ p x) = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  have hunion : (s.filter p) ∪ (s.filter fun x ↦ ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Number of vertices `w ∉ {u, v}` such that `{u, v, w}` receives colour `col` under
`c : Finset V → Fin 2`. -/
def colorTripleCount {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → Fin 2) (col : Fin 2) (u v : V) : ℕ :=
  #(((Finset.univ.erase u).erase v).filter fun w ↦ c {u, v, w} = col)

/-- Definitional unfolding of `colorTripleCount`. -/
lemma colorTripleCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → Fin 2) (col : Fin 2) (u v : V) :
    colorTripleCount c col u v =
      #(((Finset.univ.erase u).erase v).filter fun w ↦ c {u, v, w} = col) := rfl

/-- `colorTripleCount` is symmetric in `u` and `v`. -/
lemma colorTripleCount_comm {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → Fin 2) (col : Fin 2) (u v : V) :
    colorTripleCount c col u v = colorTripleCount c col v u := by
  simp only [colorTripleCount_def, Finset.erase_right_comm]
  congr 1
  ext w
  simp [Finset.insert_comm u v {w}]

/-- Sum of red (`1`) and blue (`0`) triple counts on any pair of distinct vertices `u ≠ v`. -/
lemma colorTripleCount_one_add_zero {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → Fin 2) {u v : V} (huv : u ≠ v) :
    colorTripleCount c 1 u v + colorTripleCount c 0 u v = Fintype.card V - 2 := by
  have hpart :
      #(((Finset.univ.erase u).erase v).filter fun w ↦ c {u, v, w} = 1) +
        #(((Finset.univ.erase u).erase v).filter fun w ↦ ¬ c {u, v, w} = 1) =
      #((Finset.univ.erase u).erase v) :=
    card_filter_add_card_filter_not _ _
  have hneg :
      (((Finset.univ.erase u).erase v).filter fun w ↦ ¬ c {u, v, w} = 1) =
        (((Finset.univ.erase u).erase v).filter fun w ↦ c {u, v, w} = 0) := by
    ext w
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    generalize c {u, v, w} = x
    fin_cases x <;> decide
  have hvmem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have herase : #((Finset.univ.erase u).erase v) = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem hvmem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
    omega
  rw [colorTripleCount_def, colorTripleCount_def, ← hneg, hpart, herase]

/-- Finset of vertices `v ≠ u` such that `{u, v}` lies in fewer than `d` triples of colour
`col`. -/
def sparseColorPairs {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → Fin 2) (col : Fin 2) (d : ℕ) (u : V) : Finset V :=
  (Finset.univ.erase u).filter fun v ↦ colorTripleCount c col u v < d

/-- Definitional unfolding of `sparseColorPairs`. -/
lemma sparseColorPairs_def {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → Fin 2) (col : Fin 2) (d : ℕ) (u : V) :
    sparseColorPairs c col d u =
      (Finset.univ.erase u).filter fun v ↦ colorTripleCount c col u v < d := rfl

/-- Membership characterization of `sparseColorPairs`. -/
@[simp, grind =]
lemma mem_sparseColorPairs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {c : Finset V → Fin 2} {col : Fin 2} {d : ℕ} {u v : V} :
    v ∈ sparseColorPairs c col d u ↔ v ≠ u ∧ colorTripleCount c col u v < d := by
  simp [sparseColorPairs_def]

/-- Around any vertex `u` in a `2`-coloured complete `3`-uniform hypergraph on at least
`d_r + d_b + 1` vertices (`1 ≤ d_r, d_b`), either fewer than `2 * d_b` pairs `uv` lie in fewer
than `d_r` red (`1`) triples, or fewer than `2 * d_r` pairs `uv` lie in fewer than `d_b` blue
(`0`) triples. -/
theorem exists_few_red_or_blue_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → Fin 2) {d_r d_b : ℕ} (hdr : 1 ≤ d_r) (hdb : 1 ≤ d_b)
    (hcard : d_r + d_b + 1 ≤ Fintype.card V) (u : V) :
    (sparseColorPairs c 1 d_r u).card < 2 * d_b ∨
      (sparseColorPairs c 0 d_b u).card < 2 * d_r := by
  by_contra hnot
  push Not at hnot
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hnot.1
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hnot.2
  have hdisj : Disjoint R B := by
    rw [Finset.disjoint_left]
    intro v hvR hvB
    obtain ⟨hvu, hred⟩ := mem_sparseColorPairs_iff.mp (hRsub hvR)
    obtain ⟨_, hblue⟩ := mem_sparseColorPairs_iff.mp (hBsub hvB)
    have hsum := colorTripleCount_one_add_zero c hvu.symm
    omega
  let P : Finset (V × V) := R ×ˢ B
  let Q₁ : Finset (V × V) := P.filter fun p ↦ c {u, p.1, p.2} = 1
  let Q₀ : Finset (V × V) := P.filter fun p ↦ c {u, p.1, p.2} = 0
  have hPcov : P.card ≤ Q₁.card + Q₀.card := by
    have hsub : P ⊆ Q₁ ∪ Q₀ := by
      intro p hp
      simp only [Q₁, Q₀, Finset.mem_union, Finset.mem_filter, hp, true_and]
      generalize c {u, p.1, p.2} = x
      fin_cases x <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le Q₁ Q₀)
  have hQ₁ : Q₁.card ≤ 2 * d_b * (d_r - 1) := by
    have hfib : Q₁.card = ∑ x ∈ R, #(Q₁.filter fun p ↦ p.1 = x) := by
      have h := Finset.sum_fiberwise_of_maps_to (s := Q₁) (t := R) (g := Prod.fst)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) (fun _ ↦ 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
      exact h.symm
    rw [hfib]
    calc ∑ x ∈ R, #(Q₁.filter fun p ↦ p.1 = x)
        ≤ ∑ _x ∈ R, (d_r - 1) := by
          refine Finset.sum_le_sum fun x hxR ↦ ?_
          obtain ⟨hxu, hred⟩ := mem_sparseColorPairs_iff.mp (hRsub hxR)
          have hle : #(Q₁.filter fun p ↦ p.1 = x) ≤ colorTripleCount c 1 u x := by
            rw [colorTripleCount_def]
            refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
            · intro p hp
              obtain ⟨hpQ, hpx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
              obtain ⟨hpP, hcol⟩ := Finset.mem_filter.mp hpQ
              have hyB : p.2 ∈ B := (Finset.mem_product.mp hpP).2
              have hyu : p.2 ≠ u := (mem_sparseColorPairs_iff.mp (hBsub hyB)).1
              have hyx : p.2 ≠ x := fun h ↦
                Finset.disjoint_left.mp hdisj hxR (h ▸ hyB)
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true]
              refine ⟨⟨hyx, hyu⟩, ?_⟩
              simpa [hpx] using hcol
            · intro p₁ hp₁ p₂ hp₂ hy
              have hx₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
              have hx₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
              exact Prod.ext (hx₁.trans hx₂.symm) hy
          omega
      _ = 2 * d_b * (d_r - 1) := by simp [hRcard]
  have hQ₀ : Q₀.card ≤ 2 * d_r * (d_b - 1) := by
    have hfib : Q₀.card = ∑ y ∈ B, #(Q₀.filter fun p ↦ p.2 = y) := by
      have h := Finset.sum_fiberwise_of_maps_to (s := Q₀) (t := B) (g := Prod.snd)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2) (fun _ ↦ 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
      exact h.symm
    rw [hfib]
    calc ∑ y ∈ B, #(Q₀.filter fun p ↦ p.2 = y)
        ≤ ∑ _y ∈ B, (d_b - 1) := by
          refine Finset.sum_le_sum fun y hyB ↦ ?_
          obtain ⟨hyu, hblue⟩ := mem_sparseColorPairs_iff.mp (hBsub hyB)
          have hle : #(Q₀.filter fun p ↦ p.2 = y) ≤ colorTripleCount c 0 u y := by
            rw [colorTripleCount_def]
            refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
            · intro p hp
              obtain ⟨hpQ, hpy⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
              obtain ⟨hpP, hcol⟩ := Finset.mem_filter.mp hpQ
              have hxR : p.1 ∈ R := (Finset.mem_product.mp hpP).1
              have hxu : p.1 ≠ u := (mem_sparseColorPairs_iff.mp (hRsub hxR)).1
              have hxy : p.1 ≠ y := fun h ↦
                Finset.disjoint_left.mp hdisj (h ▸ hxR) hyB
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true]
              refine ⟨⟨hxy, hxu⟩, ?_⟩
              have hcomm : ({u, y, p.1} : Finset V) = {u, p.1, p.2} := by
                ext z
                simp only [Finset.mem_insert, Finset.mem_singleton, hpy]
                tauto
              rw [hcomm]
              exact hcol
            · intro p₁ hp₁ p₂ hp₂ hx
              have hy₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
              have hy₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
              exact Prod.ext hx (hy₁.trans hy₂.symm)
          omega
      _ = 2 * d_r * (d_b - 1) := by simp [hBcard]
  have hPcard : P.card = 4 * d_r * d_b := by
    simp only [P, Finset.card_product, hRcard, hBcard]
    ring
  have h4 : 4 * d_r * d_b = 2 * (2 * d_r * d_b) := by ring
  have hlt : 2 * d_b * (d_r - 1) + 2 * d_r * (d_b - 1) < 2 * (2 * d_r * d_b) := by
    have h1 : 2 * d_b * (d_r - 1) + 2 * d_b = 2 * d_r * d_b := by
      cases d_r with
      | zero => omega
      | succ k => simp; ring
    have h2 : 2 * d_r * (d_b - 1) + 2 * d_r = 2 * d_r * d_b := by
      cases d_b with
      | zero => omega
      | succ k => simp; ring
    omega
  omega

end SparsePairs

/-! ### 2. Auxiliary graphs and the Ramsey upper bound for generalised hedgehogs -/

section UpperBound

/-- Auxiliary simple graph on `Fin N` joining distinct vertices `u ≠ v` whose pair `{u, v}`
lies in fewer than `d` triples of colour `col`. -/
def colorSparseGraph {N : ℕ} (c : Finset (Fin N) → Fin 2) (col : Fin 2) (d : ℕ) :
    SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ colorTripleCount c col u v < d
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [colorTripleCount_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelColorSparseGraph {N : ℕ}
    (c : Finset (Fin N) → Fin 2) (col : Fin 2) (d : ℕ) :
    DecidableRel (colorSparseGraph c col d).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ colorTripleCount c col u v < d))

private lemma colorSparseGraph_neighborFinset_eq {N : ℕ}
    (c : Finset (Fin N) → Fin 2) (col : Fin 2) (d : ℕ) (u : Fin N) :
    (colorSparseGraph c col d).neighborFinset u = sparseColorPairs c col d u := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  simp only [colorSparseGraph, mem_sparseColorPairs_iff, ne_comm]

private lemma colorSparseGraph_degree_eq {N : ℕ}
    (c : Finset (Fin N) → Fin 2) (col : Fin 2) (d : ℕ) (u : Fin N) :
    (colorSparseGraph c col d).degree u = (sparseColorPairs c col d u).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, colorSparseGraph_neighborFinset_eq]

/-- The body `2`-shadow graph of a `3`-uniform hypergraph `F` with body `B` and spikes `S`:
distinct body vertices `x, y ∈ B` are adjacent if `{x, y, s} ∈ F.edges` for some `s ∈ S`. -/
def bodyShadowGraph {V : Type*} [DecidableEq V] (F : UniformHypergraph 3 V)
    (B S : Finset V) : SimpleGraph {x : V // x ∈ B} where
  Adj x y := x ≠ y ∧ ∃ s ∈ S, ({x.1, y.1, s} : Finset V) ∈ F.edges
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨s, hs, he⟩
    refine ⟨s, hs, ?_⟩
    rwa [Finset.insert_comm x.1 y.1 {s}] at he⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma bodyShadowGraph_card_edgeFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 V} {B S : Finset V}
    (hgen : IsGeneralisedHedgehogWith F B S)
    [Fintype (bodyShadowGraph F B S).edgeSet] :
    #(bodyShadowGraph F B S).edgeFinset ≤ S.card := by
  classical
  rcases hgen with ⟨_, _, hspike, hedges⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · have hemp : (bodyShadowGraph F B ∅).edgeFinset = ∅ := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ a b =>
        rintro ⟨_, s, hs, _⟩
        exact Finset.notMem_empty s hs
    simp [hemp]
  have hex : ∀ e ∈ (bodyShadowGraph F B S).edgeFinset,
      ∃ s ∈ S, ∀ x y : {x : V // x ∈ B}, e = s(x, y) → ({x.1, y.1, s} : Finset V) ∈ F.edges := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, s, hsS, hsEdge⟩ := he
      refine ⟨s, hsS, fun x y hxy ↦ ?_⟩
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsEdge
      · rw [Finset.insert_comm] at hsEdge
        exact hsEdge
  choose phi hphiS hphiEdge using fun e (he : e ∈ (bodyShadowGraph F B S).edgeFinset) ↦
    hex e he
  let phiTotal : Sym2 {x : V // x ∈ B} → V := fun e ↦
    if he : e ∈ (bodyShadowGraph F B S).edgeFinset then phi e he else s₀
  have hphiTotal_mem : ∀ e (he : e ∈ (bodyShadowGraph F B S).edgeFinset), phiTotal e ∈ S := by
    intro e he
    simp only [phiTotal, dite_eq_left he]
    exact hphiS e he
  have hphiTotal_edge : ∀ e (he : e ∈ (bodyShadowGraph F B S).edgeFinset)
      (x y : {x : V // x ∈ B}), e = s(x, y) → ({x.1, y.1, phiTotal e} : Finset V) ∈ F.edges := by
    intro e he x y hxy
    have hval : phiTotal e = phi e he := by
      simp only [phiTotal, dite_eq_left he]
    rw [hval]
    exact hphiEdge e he x y hxy
  refine Finset.card_le_card_of_injOn phiTotal
    (fun e he ↦ hphiTotal_mem e (Finset.mem_coe.mp he))
    (fun e₁ he₁' e₂ he₂' heq ↦ ?_)
  have he₁ : e₁ ∈ (bodyShadowGraph F B S).edgeFinset := Finset.mem_coe.mp he₁'
  have he₂ : e₂ ∈ (bodyShadowGraph F B S).edgeFinset := Finset.mem_coe.mp he₂'
  set s := phiTotal e₁
  have hsS : s ∈ S := hphiTotal_mem e₁ he₁
  obtain ⟨_, _, huniq⟩ := hspike s hsS
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      have hne₁ : x₁ ≠ y₁ := (SimpleGraph.mem_edgeFinset.mp he₁).1
      have hne₂ : x₂ ≠ y₂ := (SimpleGraph.mem_edgeFinset.mp he₂).1
      have hp₁ : ({x₁.1, y₁.1} : Finset V) ∈ B.powersetCard 2 := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.insert_subset x₁.2 (Finset.singleton_subset_iff.mpr y₁.2), ?_⟩
        exact Finset.card_pair (Subtype.coe_ne_coe.mpr hne₁)
      have hp₂ : ({x₂.1, y₂.1} : Finset V) ∈ B.powersetCard 2 := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.insert_subset x₂.2 (Finset.singleton_subset_iff.mpr y₂.2), ?_⟩
        exact Finset.card_pair (Subtype.coe_ne_coe.mpr hne₂)
      have he₁' : insert s ({x₁.1, y₁.1} : Finset V) ∈ F.edges := by
        have hset : insert s ({x₁.1, y₁.1} : Finset V) = {x₁.1, y₁.1, s} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hset]
        exact hphiTotal_edge s(x₁, y₁) he₁ x₁ y₁ rfl
      have he₂' : insert s ({x₂.1, y₂.1} : Finset V) ∈ F.edges := by
        have hset : insert s ({x₂.1, y₂.1} : Finset V) = {x₂.1, y₂.1, s} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hset, heq]
        exact hphiTotal_edge s(x₂, y₂) he₂ x₂ y₂ rfl
      have hpair_eq : ({x₁.1, y₁.1} : Finset V) = {x₂.1, y₂.1} :=
        (huniq _ ⟨hp₁, he₁'⟩).trans (huniq _ ⟨hp₂, he₂'⟩).symm
      have hx₁_mem : x₁.1 ∈ ({x₂.1, y₂.1} : Finset V) :=
        hpair_eq ▸ Finset.mem_insert_self x₁.1 {y₁.1}
      have hy₁_mem : y₁.1 ∈ ({x₂.1, y₂.1} : Finset V) :=
        hpair_eq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y₁.1))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem hy₁_mem
      rcases hx₁_mem with hx1x2 | hx1y2 <;> rcases hy₁_mem with hy1x2 | hy1y2
      · exact absurd (Subtype.ext (hx1x2.trans hy1x2.symm)) hne₁
      · rw [Subtype.ext hx1x2, Subtype.ext hy1y2]
      · rw [Subtype.ext hx1y2, Subtype.ext hy1x2, Sym2.eq_swap]
      · exact absurd (Subtype.ext (hx1y2.trans hy1y2.symm)) hne₁

private lemma bodyShadowGraph_degeneracy_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 V} {B S : Finset V}
    (hgen : IsGeneralisedHedgehogWith F B S) :
    (bodyShadowGraph F B S).degeneracy ^ 2 ≤ 2 * S.card := by
  classical
  let G := bodyShadowGraph F B S
  set D := G.degeneracy
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · simp [hD0]
  · have hnot : ¬ G.IsSubgraphDegenerate (D - 1) := by
      rw [← G.degeneracy_le_iff_of_finite]
      omega
    rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce] at hnot
    push Not at hnot
    obtain ⟨W, hWne, hdeg⟩ := hnot
    let GW := G.induce (W : Set {x : V // x ∈ B})
    have hdeg' : ∀ v : (W : Set {x : V // x ∈ B}), D ≤ GW.degree v := by
      intro v
      have h := hdeg v
      change D - 1 < GW.degree v at h
      omega
    obtain ⟨v₀, hv₀⟩ := hWne
    have hD_lt : D < W.card := by
      have h1 : D ≤ GW.degree ⟨v₀, hv₀⟩ := hdeg' ⟨v₀, hv₀⟩
      have h2 : GW.degree ⟨v₀, hv₀⟩ < Fintype.card (W : Set {x : V // x ∈ B}) :=
        GW.degree_lt_card_verts ⟨v₀, hv₀⟩
      simpa [Fintype.card_coe] using lt_of_le_of_lt h1 h2
    have hsum : W.card * D ≤ 2 * #GW.edgeFinset := by
      rw [← GW.sum_degrees_eq_twice_card_edges]
      calc W.card * D
          = ∑ _v : (W : Set {x : V // x ∈ B}), D := by simp
        _ ≤ ∑ v : (W : Set {x : V // x ∈ B}), GW.degree v :=
            Finset.sum_le_sum fun v _ ↦ hdeg' v
    have hedge_le : #GW.edgeFinset ≤ #G.edgeFinset := by
      refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ ?_
      · intro e he
        have he' := SimpleGraph.mem_edgeFinset.mp (Finset.mem_coe.mp he)
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ a b =>
          exact he'
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
    have hG_le : #G.edgeFinset ≤ S.card := bodyShadowGraph_card_edgeFinset_le hgen
    have hmul : D * (D + 1) ≤ W.card * D := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right D hD_lt
    nlinarith

private lemma two_mul_add_one_le_floor_ten_rpow {n : ℕ} (hn : 1 ≤ n) :
    2 * n + 1 ≤ ⌊(10 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)⌋₊ := by
  refine Nat.le_floor ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_ge_one
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hsplit : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hn_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  push_cast
  nlinarith

private lemma four_mul_deg_bound_le_floor_ten_rpow {n D : ℕ} (hn : 1 ≤ n) (hD : D ^ 2 ≤ 2 * n) :
    4 * D * n + 2 * n + 1 ≤ ⌊(10 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)⌋₊ := by
  refine Nat.le_floor ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_ge_one
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hD_sq : (D : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by exact_mod_cast hD
  have hD_le_sqrt : (D : ℝ) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.le_sqrt_of_sq_le hD_sq
  have hsqrt2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hD_le : (D : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) :=
    hD_le_sqrt.trans (mul_le_mul_of_nonneg_right hsqrt2 hsqrt_nonneg)
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hsplit : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hn_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  push_cast
  nlinarith

private lemma embeds_generalisedHedgehog_of_majority_low_degree {n N : ℕ}
    {c : Finset (Fin N) → Fin 2} {col : Fin 2} {V₁ : Finset (Fin N)}
    (hV₁_card : N ≤ 2 * V₁.card)
    (hV₁_deg : ∀ u ∈ V₁, (colorSparseGraph c col n).degree u ≤ 2 * n)
    {F : UniformHypergraph 3 (Fin n)} (hF : IsGeneralisedHedgehog F)
    (hN_bound : ∀ D : ℕ, D ^ 2 ≤ 2 * n → 4 * D * n + 2 * n + 1 ≤ N) :
    F.Embeds (edgeColorSubhypergraph 3 N c col) := by
  classical
  rw [isGeneralisedHedgehog_def] at hF
  obtain ⟨B, S, hBS⟩ := hF
  rcases hBS with ⟨hdisj, hunion, hspike, hedges⟩
  have hBS_sum : B.card + S.card = n := by
    have h1 : (B ∪ S).card = n := by rw [hunion, Finset.card_univ, Fintype.card_fin]
    rwa [Finset.card_union_of_disjoint hdisj] at h1
  have hB_le : B.card ≤ n := by omega
  have hS_le : S.card ≤ n := by omega
  let Fbody := bodyShadowGraph F B S
  let D := Fbody.degeneracy
  have hD_sq : D ^ 2 ≤ 2 * n :=
    (bodyShadowGraph_degeneracy_sq_le ⟨hdisj, hunion, hspike, hedges⟩).trans (by omega)
  have hV₁_room : 2 * D * n + n < V₁.card := by
    have hN_le := hN_bound D hD_sq
    have hmul : 2 * (2 * D * n + n) = 4 * D * n + 2 * n := by ring
    omega
  obtain ⟨ord, hord⟩ := Fbody.isDegenerate_degeneracy_of_finite
  have hord_card :=
    SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord
  let m := Nat.card {x : Fin n // x ∈ B}
  have hm_eq : m = B.card := by simp [m]
  have hm_le : m ≤ n := hm_eq ▸ hB_le
  have hbody_ind : ∀ (k : ℕ) (hk : k ≤ m), ∃ f : Fin k → Fin N,
      Function.Injective f ∧
      (∀ i : Fin k, f i ∈ V₁) ∧
      (∀ i j : Fin k,
        Fbody.Adj (ord ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
          (ord ⟨j.1, lt_of_lt_of_le j.2 hk⟩) →
        ¬ (colorSparseGraph c col n).Adj (f i) (f j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨f, hfinj, hfV₁, hfnonadj⟩ := ih (Nat.le_of_succ_le hk_le)
      let idx : Fin m := ⟨k, hk_le⟩
      let used : Finset (Fin N) := Finset.univ.image f
      let earlier : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
        Fbody.Adj (ord ⟨j.1, lt_trans j.2 hk_le⟩) (ord idx)
      have hearlier_le : earlier.card ≤ D := by
        have hsub : earlier.card ≤ #(Fbody.earlierNeighborFinset ord idx) := by
          refine Finset.card_le_card_of_injOn
            (fun j : Fin k ↦ (⟨j.1, lt_trans j.2 hk_le⟩ : Fin m)) ?_ ?_
          · intro j hj
            have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
            rw [Finset.mem_coe, SimpleGraph.mem_earlierNeighborFinset]
            exact ⟨Fin.mk_lt_mk.mpr j.2, hj'.2⟩
          · intro j₁ _ j₂ _ h
            exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
        exact hsub.trans (hord_card idx)
      let badNbrs : Finset (Fin N) :=
        earlier.biUnion fun j ↦ (colorSparseGraph c col n).neighborFinset (f j)
      have hbad_le : badNbrs.card ≤ 2 * D * n := by
        calc badNbrs.card
            ≤ ∑ j ∈ earlier, #((colorSparseGraph c col n).neighborFinset (f j)) :=
              Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ earlier, 2 * n := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [SimpleGraph.card_neighborFinset_eq_degree]
              exact hV₁_deg (f j) (hfV₁ j)
          _ = earlier.card * (2 * n) := by simp
          _ ≤ D * (2 * n) := Nat.mul_le_mul_right (2 * n) hearlier_le
          _ = 2 * D * n := by ring
      have hused_le : used.card ≤ n := by
        calc used.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := Fintype.card_fin k
          _ ≤ n := by omega
      have hforbid_lt : (used ∪ badNbrs).card < V₁.card := by
        calc (used ∪ badNbrs).card
            ≤ used.card + badNbrs.card := Finset.card_union_le used badNbrs
          _ ≤ n + 2 * D * n := Nat.add_le_add hused_le hbad_le
          _ = 2 * D * n + n := Nat.add_comm _ _
          _ < V₁.card := hV₁_room
      have hdiff_ne : (V₁ \ (used ∪ badNbrs)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : V₁ ⊆ used ∪ badNbrs := Finset.sdiff_eq_empty_iff_subset.mp hemp
        exact not_lt_of_ge (Finset.card_le_card hsub) hforbid_lt
      obtain ⟨u_new, hu_new⟩ := hdiff_ne
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hu_new
      obtain ⟨huV₁, hu_not_used, hu_not_bad⟩ := hu_new
      let f' : Fin (k + 1) → Fin N := fun i ↦
        if h : i.1 < k then f ⟨i.1, h⟩ else u_new
      refine ⟨f', ?_, ?_, ?_⟩
      · intro i j heq
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [f', hi, hj, ↓reduceDIte] at heq
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hfinj heq))
        · simp only [f', hi, hj, ↓reduceDIte] at heq
          exact absurd
            (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨i.1, hi⟩ : Fin k)))
            hu_not_used
        · simp only [f', hi, hj, ↓reduceDIte] at heq
          exact absurd
            (heq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨j.1, hj⟩ : Fin k)))
            hu_not_used
        · exact Fin.ext (by omega)
      · intro i
        by_cases hi : i.1 < k
        · simp only [f', hi, ↓reduceDIte]
          exact hfV₁ ⟨i.1, hi⟩
        · simp only [f', hi, ↓reduceDIte]
          exact huV₁
      · intro i j hadj
        have hij : i ≠ j := fun h ↦
          Fbody.ne_of_adj hadj
            (congrArg (fun x : Fin (k + 1) ↦ ord ⟨x.1, lt_of_lt_of_le x.2 hk_le⟩) h)
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [f', hi, hj, ↓reduceDIte]
          exact hfnonadj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hadj
        · have hj_val : j.1 = k := by omega
          have hj_eq : (⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ : Fin m) = idx := Fin.ext hj_val
          have hi_earlier : (⟨i.1, hi⟩ : Fin k) ∈ earlier := by
            simp only [earlier, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [hj_eq] at hadj
          simp only [f', hi, hj, ↓reduceDIte]
          intro hadjΓ
          apply hu_not_bad
          rw [Finset.mem_biUnion]
          refine ⟨⟨i.1, hi⟩, hi_earlier, ?_⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact hadjΓ
        · have hi_val : i.1 = k := by omega
          have hi_eq : (⟨i.1, lt_of_lt_of_le i.2 hk_le⟩ : Fin m) = idx := Fin.ext hi_val
          have hj_earlier : (⟨j.1, hj⟩ : Fin k) ∈ earlier := by
            simp only [earlier, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hi_eq] at hadj
            exact hadj.symm
          simp only [f', hi, hj, ↓reduceDIte]
          intro hadjΓ
          apply hu_not_bad
          rw [Finset.mem_biUnion]
          refine ⟨⟨j.1, hj⟩, hj_earlier, ?_⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact hadjΓ.symm
        · exact absurd (Fin.ext (by omega)) hij
  obtain ⟨fBodyIdx, hfBodyIdx_inj, _, hfBodyIdx_nonadj⟩ := hbody_ind m (le_refl m)
  let gBody : {x : Fin n // x ∈ B} → Fin N := fun x ↦ fBodyIdx (ord.symm x)
  have hgBody_inj : Function.Injective gBody :=
    hfBodyIdx_inj.comp ord.symm.injective
  have hgBody_nonadj : ∀ x y : {x : Fin n // x ∈ B},
      Fbody.Adj x y → ¬ (colorSparseGraph c col n).Adj (gBody x) (gBody y) := by
    intro x y hadj
    have hadj' : Fbody.Adj (ord ⟨(ord.symm x).1, (ord.symm x).2⟩)
        (ord ⟨(ord.symm y).1, (ord.symm y).2⟩) := by
      simpa using hadj
    exact hfBodyIdx_nonadj (ord.symm x) (ord.symm y) hadj'
  let l := S.card
  let ordS : Fin l ≃ {s : Fin n // s ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [l])).symm
  have hspike_endpoints : ∀ s : {s : Fin n // s ∈ S},
      ∃ x y : {x : Fin n // x ∈ B},
        insert s.1 ({x.1, y.1} : Finset (Fin n)) ∈ F.edges ∧
        n ≤ colorTripleCount c col (gBody x) (gBody y) := by
    intro s
    obtain ⟨p, ⟨hpB, hpEdge⟩, _⟩ := hspike s.1 s.2
    rw [Finset.mem_powersetCard] at hpB
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hpB.2
    have haB : a ∈ B := hpB.1 (Finset.mem_insert_self a {b})
    have hbB : b ∈ B := hpB.1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b)))
    let x : {x : Fin n // x ∈ B} := ⟨a, haB⟩
    let y : {x : Fin n // x ∈ B} := ⟨b, hbB⟩
    have hxy : x ≠ y := fun h ↦ hab (congrArg Subtype.val h)
    have hadj : Fbody.Adj x y := by
      refine ⟨hxy, s.1, s.2, ?_⟩
      have hset : ({a, b, s.1} : Finset (Fin n)) = insert s.1 {a, b} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]
      exact hpEdge
    have hnonadj := hgBody_nonadj x y hadj
    have hne_g : gBody x ≠ gBody y := fun h ↦ hxy (hgBody_inj h)
    have hcount : n ≤ colorTripleCount c col (gBody x) (gBody y) := by
      by_contra hlt
      push Not at hlt
      exact hnonadj ⟨hne_g, hlt⟩
    exact ⟨x, y, hpEdge, hcount⟩
  choose xOf yOf hEdgeOf hCountOf using hspike_endpoints
  have hspike_ind : ∀ (k : ℕ) (hk : k ≤ l), ∃ f : Fin k → Fin N,
      Function.Injective f ∧
      (∀ j : Fin k, f j ∉ Finset.univ.image gBody) ∧
      (∀ j : Fin k,
        let s := ordS ⟨j.1, lt_of_lt_of_le j.2 hk⟩
        c {gBody (xOf s), gBody (yOf s), f j} = col) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨f, hfinj, hfdisj, hfcol⟩ := ih (Nat.le_of_succ_le hk_le)
      let idxS : Fin l := ⟨k, hk_le⟩
      let s₀ := ordS idxS
      let u₀ := gBody (xOf s₀)
      let v₀ := gBody (yOf s₀)
      let cand : Finset (Fin N) :=
        ((Finset.univ.erase u₀).erase v₀).filter fun w ↦ c {u₀, v₀, w} = col
      let usedAll : Finset (Fin N) :=
        (Finset.univ.image gBody) ∪ (Finset.univ.image f)
      have hused_lt : usedAll.card < cand.card := by
        have h1 : usedAll.card ≤ B.card + k := by
          calc usedAll.card
              ≤ #(Finset.univ.image gBody) + #(Finset.univ.image f) :=
                Finset.card_union_le _ _
            _ ≤ (Finset.univ : Finset {x : Fin n // x ∈ B}).card +
                  (Finset.univ : Finset (Fin k)).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = B.card + k := by simp
        have h2 : cand.card = colorTripleCount c col u₀ v₀ := rfl
        have h3 : n ≤ colorTripleCount c col u₀ v₀ := hCountOf s₀
        omega
      have hdiff_ne : (cand \ usedAll).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : cand ⊆ usedAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
        exact not_lt_of_ge (Finset.card_le_card hsub) hused_lt
      obtain ⟨w_new, hw_new⟩ := hdiff_ne
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hw_new
      obtain ⟨hw_cand, hw_not_body, hw_not_f⟩ := hw_new
      let f' : Fin (k + 1) → Fin N := fun j ↦
        if h : j.1 < k then f ⟨j.1, h⟩ else w_new
      refine ⟨f', ?_, ?_, ?_⟩
      · intro i j heq
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [f', hi, hj, ↓reduceDIte] at heq
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hfinj heq))
        · simp only [f', hi, hj, ↓reduceDIte] at heq
          exact absurd
            (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨i.1, hi⟩ : Fin k)))
            hw_not_f
        · simp only [f', hi, hj, ↓reduceDIte] at heq
          exact absurd
            (heq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨j.1, hj⟩ : Fin k)))
            hw_not_f
        · exact Fin.ext (by omega)
      · intro j
        by_cases hj : j.1 < k
        · simp only [f', hj, ↓reduceDIte]
          exact hfdisj ⟨j.1, hj⟩
        · simp only [f', hj, ↓reduceDIte]
          exact hw_not_body
      · intro j
        by_cases hj : j.1 < k
        · simp only [f', hj, ↓reduceDIte]
          exact hfcol ⟨j.1, hj⟩
        · have hj_val : j.1 = k := by omega
          have hj_eq : (⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ : Fin l) = idxS :=
            Fin.ext hj_val
          simp only [f', hj, ↓reduceDIte, hj_eq]
          exact (Finset.mem_filter.mp hw_cand).2
  obtain ⟨fSpikeIdx, hfSpikeIdx_inj, hfSpikeIdx_disj, hfSpikeIdx_col⟩ :=
    hspike_ind l (le_refl l)
  let gSpike : {s : Fin n // s ∈ S} → Fin N := fun s ↦ fSpikeIdx (ordS.symm s)
  have hgSpike_inj : Function.Injective gSpike :=
    hfSpikeIdx_inj.comp ordS.symm.injective
  have hgSpike_disj : ∀ s : {s : Fin n // s ∈ S}, gSpike s ∉ Finset.univ.image gBody :=
    fun s ↦ hfSpikeIdx_disj (ordS.symm s)
  have hgSpike_col : ∀ s : {s : Fin n // s ∈ S},
      c {gBody (xOf s), gBody (yOf s), gSpike s} = col := by
    intro s
    have h := hfSpikeIdx_col (ordS.symm s)
    simpa [gSpike] using h
  let g : Fin n → Fin N := fun v ↦
    if hv : v ∈ B then gBody ⟨v, hv⟩
    else gSpike ⟨v, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left hv⟩
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ heq
    by_cases hv₁ : v₁ ∈ B <;> by_cases hv₂ : v₂ ∈ B
    · simp only [g, hv₁, hv₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hgBody_inj heq)
    · simp only [g, hv₁, hv₂, ↓reduceDIte] at heq
      have hmem : gBody (⟨v₁, hv₁⟩ : {x : Fin n // x ∈ B}) ∈ Finset.univ.image gBody :=
        Finset.mem_image_of_mem gBody (Finset.mem_univ _)
      exact absurd (heq ▸ hmem) (hgSpike_disj _)
    · simp only [g, hv₁, hv₂, ↓reduceDIte] at heq
      have hmem : gBody (⟨v₂, hv₂⟩ : {x : Fin n // x ∈ B}) ∈ Finset.univ.image gBody :=
        Finset.mem_image_of_mem gBody (Finset.mem_univ _)
      exact absurd (heq.symm ▸ hmem) (hgSpike_disj _)
    · simp only [g, hv₁, hv₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hgSpike_inj heq)
  rw [UniformHypergraph.embeds_iff]
  refine ⟨g, UniformHypergraph.isEmbed_iff.mpr
    ⟨hg_inj, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [mem_edgeColorSubhypergraph_edges_iff]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hg_inj]
    exact F.edge_card e he
  · obtain ⟨s, hsS, p, hpB, rfl⟩ := hedges e he
    let sSub : {s : Fin n // s ∈ S} := ⟨s, hsS⟩
    obtain ⟨_, _, huniq⟩ := hspike s hsS
    have hxB : (xOf sSub).1 ∈ B := (xOf sSub).2
    have hyB : (yOf sSub).1 ∈ B := (yOf sSub).2
    have hxy_ne : (xOf sSub).1 ≠ (yOf sSub).1 := by
      have hp' := hEdgeOf sSub
      have hcard3 : (insert s ({(xOf sSub).1, (yOf sSub).1} : Finset (Fin n))).card = 3 :=
        F.edge_card _ hp'
      intro heq_xy
      rw [heq_xy, Finset.pair_eq_singleton] at hcard3
      have hle2 : (insert s ({(yOf sSub).1} : Finset (Fin n))).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega
    have hp'_mem : ({(xOf sSub).1, (yOf sSub).1} : Finset (Fin n)) ∈ B.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset hxB (Finset.singleton_subset_iff.mpr hyB),
        Finset.card_pair hxy_ne⟩
    have hp_eq : p = {(xOf sSub).1, (yOf sSub).1} :=
      (huniq p ⟨hpB, he⟩).trans (huniq _ ⟨hp'_mem, hEdgeOf sSub⟩).symm
    have hs_not_B : s ∉ B := Finset.disjoint_right.mp hdisj hsS
    have hgs : g s = gSpike sSub := by
      simp only [g, hs_not_B, ↓reduceDIte]
      rfl
    have hgx : g (xOf sSub).1 = gBody (xOf sSub) := by
      simp only [g, hxB, ↓reduceDIte]
    have hgy : g (yOf sSub).1 = gBody (yOf sSub) := by
      simp only [g, hyB, ↓reduceDIte]
    have himg : (insert s p).image g = {gBody (xOf sSub), gBody (yOf sSub), gSpike sSub} := by
      rw [hp_eq]
      ext z
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl | rfl | rfl, rfl⟩
        · exact Or.inr (Or.inr hgs)
        · exact Or.inl hgx
        · exact Or.inr (Or.inl hgy)
      · rintro (rfl | rfl | rfl)
        · exact ⟨(xOf sSub).1, Or.inr (Or.inl rfl), hgx⟩
        · exact ⟨(yOf sSub).1, Or.inr (Or.inr rfl), hgy⟩
        · exact ⟨s, Or.inl rfl, hgs⟩
    rw [himg]
    exact hgSpike_col sSub

/-- **Ramsey upper bound for generalised hedgehogs**: there exists `C > 0` (`C = 10`, valid for
all `n ≥ 1`) such that for all sufficiently large `n` and any `n`-vertex `3`-uniform generalised
hedgehogs `H, H'`, `R(H, H') ≤ C * n ^ (3 / 2 : ℝ)`. -/
theorem exists_generalisedHedgehog_ramsey_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (H H' : UniformHypergraph 3 (Fin n)),
        IsGeneralisedHedgehog H → IsGeneralisedHedgehog H' →
          (ramseyNumber H H' : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
  refine ⟨10, by norm_num, Filter.eventually_atTop.mpr ⟨1, fun n hn H H' hH hH' ↦ ?_⟩⟩
  let N : ℕ := ⌊(10 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)⌋₊
  have hramsey : IsTwoColorRamsey H H' N := by
    intro c
    let redVerts : Finset (Fin N) :=
      Finset.univ.filter fun u : Fin N ↦ (colorSparseGraph c 1 n).degree u ≤ 2 * n
    let blueVerts : Finset (Fin N) :=
      Finset.univ.filter fun u : Fin N ↦ ¬ (colorSparseGraph c 1 n).degree u ≤ 2 * n
    have hsplit : redVerts.card + blueVerts.card = N := by
      simpa [redVerts, blueVerts] using
        card_filter_add_card_filter_not Finset.univ
          (fun u : Fin N ↦ (colorSparseGraph c 1 n).degree u ≤ 2 * n)
    have hN_ge : 2 * n + 1 ≤ N := two_mul_add_one_le_floor_ten_rpow hn
    have hmaj : N ≤ 2 * redVerts.card ∨ N ≤ 2 * blueVerts.card := by omega
    rcases hmaj with hred_maj | hblue_maj
    · right
      refine embeds_generalisedHedgehog_of_majority_low_degree hred_maj ?_ hH'
        (fun D hD ↦ four_mul_deg_bound_le_floor_ten_rpow hn hD)
      intro u hu
      exact (Finset.mem_filter.mp hu).2
    · left
      refine embeds_generalisedHedgehog_of_majority_low_degree hblue_maj ?_ hH
        (fun D hD ↦ four_mul_deg_bound_le_floor_ten_rpow hn hD)
      intro u hu
      have hgt : 2 * n < (sparseColorPairs c 1 n u).card := by
        have hnot_le := (Finset.mem_filter.mp hu).2
        rw [colorSparseGraph_degree_eq] at hnot_le
        omega
      have hdic := exists_few_red_or_blue_pairs c (by omega : 1 ≤ n) (by omega : 1 ≤ n)
        (by simpa [Fintype.card_fin] using (by omega : n + n + 1 ≤ N)) u
      rcases hdic with hred_few | hblue_few
      · omega
      · rw [colorSparseGraph_degree_eq]
        omega
  have hle_N : (ramseyNumber H H' : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (ramseyNumber_le_of_isTwoColorRamsey hramsey)
  have hnonneg : (0 : ℝ) ≤ (10 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact hle_N.trans (Nat.floor_le hnonneg)

end UpperBound

end Papers.arxiv_2507_23623
