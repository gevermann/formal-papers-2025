module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
public import CslibFrontier.Computability.Complexity.Reduction.ManyOne
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Structural Coloring Guarantees, Clique Cover Duality, and Triangle Packing Bounds

This module formalizes the graph-theoretic foundations of Shyan Akmal and Tomohiro Koana,
"Graph Coloring Below Guarantees via Co-Triangle Packing" (`arXiv:2509.12347`):

* **Observation 1 (`obs:structure-guarantee`, `main.tex:224-238`)**: every finite graph `G` admits
  a proper coloring using at most `G.cliqueNum + matchingNum Gᶜ` colors, and
  `G.cliqueNum + matchingNum Gᶜ ≤ Fintype.card V` (`main.tex:240-243`).
* **Observation 2 (`obs:clique-cover`, `main.tex:433-445`)**: `p`-coloring on `G` is equivalent
  to `p`-clique cover on `Gᶜ`, both graph-theoretically and via polynomial-time reductions on
  `Cslib.Complexity.Graph`.
* **Triangle packing and modulator bounds (`main.tex:766-776`, `main.tex:825-879`)**:
  vertex-disjoint triangle packings certify clique covers of size `n - 2 * |T|` (for Dual
  Coloring) and `n - 2 * |T| - μ_out` (using a matching outside the packing), together with
  **Claim (`claim:ineq`, `main.tex:825-869`)**: for `2k` vertex-disjoint triangles covering `S`,
  a maximum matching `M_out` of size `μ_out` in `G[V \ S]`, and the `α_out` unmatched vertices
  in `V \ S`, we have `μ_out + α_out + 3 * k ≤ G.indepNum + matchingNum G`, yielding a
  clique cover of size at most `G.indepNum + matchingNum G - k`.
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Complexity SimpleGraph

/-! ### Core Graph Definitions: Matching Number, Clique Covers, and Modulators -/

section CoreDefs

variable {V : Type*}

/-- The **matching number** `μ(G)` of a simple graph `G`: the maximum cardinality of a finite
matching `M : G.Subgraph` (defined as the supremum of `M.edgeSet.ncard`). -/
noncomputable def matchingNum (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.Finite ∧ M.edgeSet.ncard = k}

/-- A family `P : Fin k → Set V` is a **clique cover** (clique partition) of `G` if every part
`P i` is a clique of `G`, distinct parts are disjoint, and every vertex belongs to some part. -/
@[expose] def IsCliqueCover (G : SimpleGraph V) {k : ℕ} (P : Fin k → Set V) : Prop :=
  (∀ i, G.IsClique (P i)) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ ∀ v : V, ∃ i, v ∈ P i

/-- A simple graph `G` is **`k`-clique-coverable** if it admits a clique cover of size `k`. -/
@[expose] def IsCliqueCoverable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set V, IsCliqueCover G P

/-- A subset `S : Set V` is an **`ℋ`-modulator** of `G` if deleting `S` yields a graph in `ℋ`. -/
@[expose] def IsModulator (ℋ : ∀ {W : Type _}, SimpleGraph W → Prop) (G : SimpleGraph V)
    (S : Set V) : Prop :=
  ℋ (G.induce Sᶜ)

/-- A subset `S : Set V` is a **`K₃`-free modulator** of `G` if `G[V \ S]` contains no triangle. -/
@[expose] def IsK3FreeModulator (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce Sᶜ).CliqueFree 3

/-- A subset `S : Set V` is a **`K₃ᶜ`-free (co-triangle-free) modulator** of `G` if `G[V \ S]`
contains no independent set of size `3`. -/
@[expose] def IsCoK3FreeModulator (G : SimpleGraph V) (S : Set V) : Prop :=
  (Gᶜ.induce Sᶜ).CliqueFree 3

/-- A subset `S : Set V` is a **`K₂ᶜ`-free (clique) modulator** of `G` if `G[V \ S]` is a clique
(equivalently `Gᶜ[V \ S]` is `K₂`-free). -/
@[expose] def IsCoK2FreeModulator (G : SimpleGraph V) (S : Set V) : Prop :=
  (Gᶜ.induce Sᶜ).CliqueFree 2

/-- Every `K₂ᶜ`-free modulator is also a `K₃ᶜ`-free modulator (`main.tex:335`). -/
lemma IsCoK2FreeModulator.isCoK3FreeModulator {G : SimpleGraph V} {S : Set V}
    (h : IsCoK2FreeModulator G S) : IsCoK3FreeModulator G S :=
  h.mono (by decide : 2 ≤ 3)

end CoreDefs

/-! ### Matching Number Characterization & Bridge to `Cslib.Complexity.Graph.maximumMatching` -/

section MatchingHelpers

variable {V : Type*}

/-- Every finite matching `M` of size `k` yields `k` vertex-disjoint adjacent pairs `(f i, g i)`. -/
private lemma exists_pairs_of_isMatching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (hfin : M.verts.Finite) :
    ∃ f g : Fin M.edgeSet.ncard → V, Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, f i ≠ g j) ∧ ∀ i, G.Adj (f i) (g i) := by
  classical
  have hEfin : M.edgeSet.Finite := by
    have hsub : M.edgeSet ⊆ (M.verts ×ˢ M.verts).image (fun p => s(p.1, p.2)) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨(u, v), ⟨M.edge_vert he, M.edge_vert (M.adj_symm he)⟩, rfl⟩
    exact ((hfin.prod hfin).image _).subset hsub
  have _ : Finite M.edgeSet := hEfin.to_subtype
  have hcard : Nat.card M.edgeSet = M.edgeSet.ncard := Nat.card_coe_set_eq M.edgeSet
  let eEquiv : Fin M.edgeSet.ncard ≃ M.edgeSet :=
    (Finite.equivFinOfCardEq hcard).symm
  have hpair : ∀ e : M.edgeSet, ∃ p : V × V, s(p.1, p.2) = e.1 ∧ M.Adj p.1 p.2 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨(u, v), rfl, he⟩
  let f : Fin M.edgeSet.ncard → V := fun i => (hpair (eEquiv i)).choose.1
  let g : Fin M.edgeSet.ncard → V := fun i => (hpair (eEquiv i)).choose.2
  have hspec : ∀ i, s(f i, g i) = (eEquiv i).1 ∧ M.Adj (f i) (g i) :=
    fun i => (hpair (eEquiv i)).choose_spec
  have huniq : ∀ {u v w : V}, M.Adj u v → M.Adj u w → v = w := fun huv huw =>
    (hM (M.edge_vert huv)).unique huv huw
  have he_eq : ∀ i j, f i = f j ∨ f i = g j → i = j := by
    intro i j h
    apply eEquiv.injective
    apply Subtype.ext
    rw [← (hspec i).1, ← (hspec j).1]
    rcases h with hff | hfg
    · have hgg := huniq (hspec i).2 (hff ▸ (hspec j).2)
      rw [hff, hgg]
    · have hsymj : M.Adj (g j) (f j) := M.adj_symm (hspec j).2
      have hgf := huniq (hspec i).2 (hfg ▸ hsymj)
      rw [hfg, hgf, Sym2.eq_swap]
  refine ⟨f, g, ?_, ?_, ?_, fun i => M.adj_sub (hspec i).2⟩
  · intro i j hij
    exact he_eq i j (Or.inl hij)
  · intro i j hij
    apply eEquiv.injective
    apply Subtype.ext
    rw [← (hspec i).1, ← (hspec j).1]
    have hsymi : M.Adj (g i) (f i) := M.adj_symm (hspec i).2
    have hsymj : M.Adj (g j) (f j) := M.adj_symm (hspec j).2
    have hff := huniq hsymi (hij ▸ hsymj)
    rw [hff, hij]
  · intro i j hij
    have hij' : i = j := he_eq i j (Or.inr hij)
    subst hij'
    have hself : M.Adj (g i) (g i) := hij ▸ (hspec i).2
    exact M.loopless.irrefl (g i) hself

/-- Conversely, `k` vertex-disjoint adjacent pairs `(f i, g i)` build a matching `M : G.Subgraph`
with finite vertex set and `M.edgeSet.ncard = k`. -/
private lemma exists_isMatching_of_pairs {G : SimpleGraph V} {k : ℕ}
    {f g : Fin k → V} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i j, f i ≠ g j) (hadj : ∀ i, G.Adj (f i) (g i)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.Finite ∧ M.edgeSet.ncard = k := by
  classical
  let M : G.Subgraph :=
    { verts := Set.range f ∪ Set.range g
      Adj := fun u v => ∃ i : Fin k, (u = f i ∧ v = g i) ∨ (u = g i ∧ v = f i)
      adj_sub := by
        rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hadj i
        · exact (hadj i).symm
      edge_vert := by
        rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      symm := ⟨by
        rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩ }
  have hM : M.IsMatching := by
    intro v hv
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨g i, ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨j, ⟨hfi, rfl⟩ | ⟨hfg', -⟩⟩
      · rw [hf hfi]
      · exact absurd hfg' (hfg i j)
    · refine ⟨f i, ⟨i, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨j, ⟨hgf, -⟩ | ⟨hgi, rfl⟩⟩
      · exact absurd hgf.symm (hfg j i)
      · rw [hg hgi]
  have hfin : M.verts.Finite := (Set.finite_range f).union (Set.finite_range g)
  let ψ : Fin k → M.edgeSet := fun i => ⟨s(f i, g i), ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hψ : Function.Bijective ψ := by
    refine ⟨fun i j hij => ?_, fun ⟨e, he⟩ => ?_⟩
    · have hval : s(f i, g i) = s(f j, g j) := congrArg Subtype.val hij
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hf h1
      · exact absurd h1 (hfg i j)
    · induction e using Sym2.ind with
      | _ u v =>
        rcases he with ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · refine ⟨i, Subtype.ext ?_⟩
          exact congrArg₂ (fun x y => s(x, y)) hu.symm hv.symm
        · refine ⟨i, Subtype.ext ?_⟩
          exact (congrArg₂ (fun x y => s(x, y)) hv.symm hu.symm).trans Sym2.eq_swap
  have hcard : M.edgeSet.ncard = k := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_fin k]
    exact (Nat.card_congr (Equiv.ofBijective ψ hψ)).symm
  exact ⟨M, hM, hfin, hcard⟩

/-- The set of endpoints of a `k`-edge matching `(f, g)` has cardinality `2 * k`. -/
lemma card_matching_verts [DecidableEq V] {k : ℕ} {f g : Fin k → V}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) :
    (Finset.univ.image f ∪ Finset.univ.image g).card = 2 * k := by
  have hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx2
    exact hfg i j hj.symm
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hg, Finset.card_fin]
  omega

/-- For finite `V`, the sizes of matchings in `G` are bounded above by `Nat.card V`. -/
private lemma bddAbove_matching_sizes [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.Finite ∧ M.edgeSet.ncard = k} := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨M, hM, hfin, rfl⟩
  obtain ⟨f, g, hf, hg, hfg, -⟩ := exists_pairs_of_isMatching hM hfin
  have h2 := card_matching_verts hf hg hfg
  have hle : (Finset.univ.image f ∪ Finset.univ.image g).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

/-- Every matching in a finite graph has at most `matchingNum G` edges. -/
lemma edgeSet_ncard_le_matchingNum [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) : M.edgeSet.ncard ≤ matchingNum G :=
  le_csSup (bddAbove_matching_sizes G) ⟨M, hM, Set.toFinite _, rfl⟩

/-- A finite graph has `k ≤ matchingNum G` iff it contains `k` vertex-disjoint adjacent pairs. -/
lemma le_matchingNum_iff_exists_pairs [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ matchingNum G ↔
      ∃ f g : Fin k → V, Function.Injective f ∧ Function.Injective g ∧
        (∀ i j, f i ≠ g j) ∧ ∀ i, G.Adj (f i) (g i) := by
  constructor
  · intro hk
    have hne : {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.Finite ∧
        M.edgeSet.ncard = k}.Nonempty := by
      refine ⟨0, ⊥, ?_, Set.finite_empty, by simp⟩
      intro v hv
      exact hv.elim
    obtain ⟨M, hM, hfin, hcard⟩ := Nat.sSup_mem hne (bddAbove_matching_sizes G)
    change M.edgeSet.ncard = matchingNum G at hcard
    obtain ⟨f, g, hf, hg, hfg, hadj⟩ := exists_pairs_of_isMatching hM hfin
    let emb : Fin k → Fin M.edgeSet.ncard := fun i => ⟨i.1, by omega⟩
    have hemb : Function.Injective emb := fun i j h =>
      Fin.ext (congrArg (fun x : Fin M.edgeSet.ncard => x.val) h)
    exact ⟨f ∘ emb, g ∘ emb, hf.comp hemb, hg.comp hemb, fun i j => hfg _ _, fun i => hadj _⟩
  · rintro ⟨f, g, hf, hg, hfg, hadj⟩
    obtain ⟨M, hM, -, hcard⟩ := exists_isMatching_of_pairs hf hg hfg hadj
    exact hcard ▸ edgeSet_ncard_le_matchingNum hM

/-- Every finite graph admits a maximum matching witnessed by disjoint adjacent pairs of size
`matchingNum G`. -/
lemma exists_max_matching_pairs [Finite V] (G : SimpleGraph V) :
    ∃ f g : Fin (matchingNum G) → V, Function.Injective f ∧ Function.Injective g ∧
      (∀ i j, f i ≠ g j) ∧ ∀ i, G.Adj (f i) (g i) :=
  le_matchingNum_iff_exists_pairs.mp le_rfl

/-- Bridge to `Cslib.Complexity.Graph.maximumMatching`: the polynomial-time maximum matching
algorithm returns exactly `matchingNum G.induced` edges. -/
theorem length_maximumMatching_eq_matchingNum (G : Graph) :
    G.maximumMatching.length = matchingNum G.induced := by
  have hmax := Graph.maximumMatchingSubgraph_isMaximumMatching G
  have hle1 : G.maximumMatching.length ≤ matchingNum G.induced := by
    rw [Graph.length_maximumMatching]
    exact edgeSet_ncard_le_matchingNum hmax.1
  have hle2 : matchingNum G.induced ≤ G.maximumMatching.length := by
    obtain ⟨f, g, hf, hg, hfg, hadj⟩ := exists_max_matching_pairs G.induced
    obtain ⟨M, hM, -, hcard⟩ := exists_isMatching_of_pairs hf hg hfg hadj
    exact hcard ▸ Graph.maximumMatching_cardinality G M hM
  omega

/-- Given a maximum matching `(f, g)` of `G`, the vertices outside `range f ∪ range g` form an
independent set in `G`. -/
lemma isIndepSet_compl_matching_verts [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {f g : Fin (matchingNum G) → V} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i j, f i ≠ g j) (hadj : ∀ i, G.Adj (f i) (g i)) :
    G.IsIndepSet
      ((Finset.univ \ (Finset.univ.image f ∪ Finset.univ.image g) : Finset V) : Set V) := by
  intro u hu v hv hne huv
  simp only [Finset.coe_sdiff, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
    Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_image, true_and, not_or, not_exists]
    at hu hv
  let f' : Fin (matchingNum G + 1) → V := Fin.snoc f u
  let g' : Fin (matchingNum G + 1) → V := Fin.snoc g v
  have hf' : Function.Injective f' := by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
    · intro _; rfl
    · intro hab
      simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab.symm (hu.1 b')
    · intro hab
      simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab (hu.1 a')
    · intro hab
      simp only [f', Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hf hab)
  have hg' : Function.Injective g' := by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
    · intro _; rfl
    · intro hab
      simp only [g', Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab.symm (hv.2 b')
    · intro hab
      simp only [g', Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab (hv.2 a')
    · intro hab
      simp only [g', Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hg hab)
  have hfg' : ∀ a b, f' a ≠ g' b := by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
    · simpa only [f', g', Fin.snoc_last] using hne
    · simpa only [f', g', Fin.snoc_last, Fin.snoc_castSucc] using Ne.symm (hu.2 b')
    · simpa only [f', g', Fin.snoc_last, Fin.snoc_castSucc] using hv.1 a'
    · simpa only [f', g', Fin.snoc_castSucc] using hfg a' b'
  have hadj' : ∀ a, G.Adj (f' a) (g' a) := by
    intro a
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · simpa only [f', g', Fin.snoc_last] using huv
    · simpa only [f', g', Fin.snoc_castSucc] using hadj a'
  have hle : matchingNum G + 1 ≤ matchingNum G :=
    le_matchingNum_iff_exists_pairs.mpr ⟨f', g', hf', hg', hfg', hadj'⟩
  omega

end MatchingHelpers

/-! ### Observation 2 (`obs:clique-cover`): Coloring vs. Clique Cover -/

/-- A graph `G` is `k`-clique-coverable iff its complement `Gᶜ` is `k`-colorable. -/
theorem isCliqueCoverable_iff_compl_colorable {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsCliqueCoverable G k ↔ Gᶜ.Colorable k := by
  constructor
  · rintro ⟨P, hcl, -, hcov⟩
    classical
    refine ⟨SimpleGraph.Coloring.mk (fun v => (hcov v).choose) ?_⟩
    intro u v huv hEq
    have hu : u ∈ P (hcov u).choose := (hcov u).choose_spec
    have hv : v ∈ P (hcov u).choose := hEq ▸ (hcov v).choose_spec
    exact huv.2 (hcl _ hu hv huv.1)
  · rintro ⟨c⟩
    refine ⟨fun i => {v | c v = i}, ?_, ?_, fun v => ⟨c v, rfl⟩⟩
    · intro i u hu v hv hne
      by_contra hna
      exact c.valid (show Gᶜ.Adj u v from ⟨hne, hna⟩) (hu.trans hv.symm)
    · intro i j hij
      rw [Set.disjoint_left]
      intro v hvi hvj
      exact hij (hvi.symm.trans hvj)

/-- **Observation (`obs:clique-cover`, `main.tex:433-445`)**, graph-theoretic form:
`G` is `p`-colorable if and only if its complement `Gᶜ` admits a clique cover of size `p`. -/
theorem colorable_iff_compl_isCliqueCoverable {V : Type*} (G : SimpleGraph V) (p : ℕ) :
    G.Colorable p ↔ IsCliqueCoverable Gᶜ p := by
  rw [isCliqueCoverable_iff_compl_colorable, compl_compl]

/-- Clique-coverability is monotone in the number of cliques. -/
lemma IsCliqueCoverable.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (h : IsCliqueCoverable G k) (hkl : k ≤ l) : IsCliqueCoverable G l := by
  rw [isCliqueCoverable_iff_compl_colorable] at h ⊢
  exact h.mono hkl

/-- Graph isomorphisms preserve clique-coverability. -/
lemma isCliqueCoverable_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : IsCliqueCoverable G k ↔ IsCliqueCoverable H k := by
  rw [isCliqueCoverable_iff_compl_colorable, isCliqueCoverable_iff_compl_colorable]
  let ec : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        change (e a ≠ e b ∧ ¬ H.Adj (e a) (e b)) ↔ (a ≠ b ∧ ¬ G.Adj a b)
        rw [e.injective.ne_iff, e.map_rel_iff] }
  exact SimpleGraph.colorable_congr ec

/-- **Clique Cover** decision problem on `Cslib.Complexity.ChromaticNumberInstance`:
`(G, p) ∈ CliqueCover` iff `G.induced` admits a clique cover of size `p`. -/
def CliqueCover : Set ChromaticNumberInstance :=
  {x | IsCliqueCoverable x.graph.induced x.colors}

/-- Membership in `CliqueCover` is `p`-clique-coverability of `G.induced`. -/
theorem mem_CliqueCover_iff {G : Graph} {p : ℕ} :
    (⟨G, p⟩ : ChromaticNumberInstance) ∈ CliqueCover ↔ IsCliqueCoverable G.induced p :=
  Iff.rfl

/-- Complementing the graph maps `ChromaticNumber` (`p`-Coloring) bijectively to `CliqueCover`
(`p`-Clique Cover) (`obs:clique-cover`, `main.tex:433-445`). -/
theorem mem_ChromaticNumber_iff_compl_mem_CliqueCover (x : ChromaticNumberInstance) :
    x ∈ ChromaticNumber ↔ (⟨x.graph.compl, x.colors⟩ : ChromaticNumberInstance) ∈ CliqueCover := by
  rcases x with ⟨G, p⟩
  rw [mem_ChromaticNumber_iff_chromaticNumber_le, SimpleGraph.chromaticNumber_le_iff_colorable,
    mem_CliqueCover_iff, isCliqueCoverable_iff_compl_colorable]
  have hcomp : (G.compl.induced : SimpleGraph {v // v ∈ G.vertices})ᶜ = G.induced :=
    (congrArg Compl.compl (Graph.induced_compl G)).trans (compl_compl G.induced)
  exact Iff.of_eq (congrArg (fun H : SimpleGraph {v // v ∈ G.vertices} => H.Colorable p) hcomp.symm)

/-- Symmetric form: `CliqueCover` on `G` equals `ChromaticNumber` on `G.compl`. -/
theorem mem_CliqueCover_iff_compl_mem_ChromaticNumber (x : ChromaticNumberInstance) :
    x ∈ CliqueCover ↔
      (⟨x.graph.compl, x.colors⟩ : ChromaticNumberInstance) ∈ ChromaticNumber := by
  rcases x with ⟨G, p⟩
  rw [mem_CliqueCover_iff, mem_ChromaticNumber_iff_chromaticNumber_le,
    SimpleGraph.chromaticNumber_le_iff_colorable, isCliqueCoverable_iff_compl_colorable]
  have hcomp : (G.compl.induced : SimpleGraph {v // v ∈ G.vertices}) = G.inducedᶜ :=
    Graph.induced_compl G
  exact Iff.of_eq (congrArg (fun H : SimpleGraph {v // v ∈ G.vertices} => H.Colorable p) hcomp.symm)

/-- **Observation (`obs:clique-cover`, `main.tex:433-445`)**, computational form:
`ChromaticNumber` (`p`-Coloring) polynomial-time reduces to `CliqueCover` (`p`-Clique Cover). -/
theorem polyTimeReducible_ChromaticNumber_CliqueCover :
    PolyTimeReducible encChromaticNumber encChromaticNumber ChromaticNumber CliqueCover := by
  refine ⟨fun x => ⟨x.graph.compl, x.colors⟩, ?_, mem_ChromaticNumber_iff_compl_mem_CliqueCover⟩
  have h1 : Turing.MultiTapeTM.ComputableInPolyTime (fun x : ChromaticNumberInstance => x.graph)
      encChromaticNumber encGraph := by fun_prop
  have h2 : Turing.MultiTapeTM.ComputableInPolyTime (fun x : ChromaticNumberInstance => x.colors)
      encChromaticNumber Turing.MultiTapeTM.encNat := by fun_prop
  exact encChromaticNumber_mk_polyTime (Graph.computableInPolyTime_compl.comp h1) h2

/-- Reverse polynomial-time reduction from `CliqueCover` to `ChromaticNumber`
(`obs:clique-cover`, `main.tex:433-445`). -/
theorem polyTimeReducible_CliqueCover_ChromaticNumber :
    PolyTimeReducible encChromaticNumber encChromaticNumber CliqueCover ChromaticNumber := by
  refine ⟨fun x => ⟨x.graph.compl, x.colors⟩, ?_, mem_CliqueCover_iff_compl_mem_ChromaticNumber⟩
  have h1 : Turing.MultiTapeTM.ComputableInPolyTime (fun x : ChromaticNumberInstance => x.graph)
      encChromaticNumber encGraph := by fun_prop
  have h2 : Turing.MultiTapeTM.ComputableInPolyTime (fun x : ChromaticNumberInstance => x.colors)
      encChromaticNumber Turing.MultiTapeTM.encNat := by fun_prop
  exact encChromaticNumber_mk_polyTime (Graph.computableInPolyTime_compl.comp h1) h2

/-! ### Observation 1 (`obs:structure-guarantee`): Stronger Structural Guarantee -/

/-- Helper: given a `k`-edge matching `(f, g)` in `G`, `G` is clique-coverable by
`Fintype.card V - k` cliques (each matching edge plus singletons for unmatched vertices). -/
lemma isCliqueCoverable_of_matching_pairs {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {f g : Fin k → V} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) (hadj : ∀ i, G.Adj (f i) (g i)) :
    IsCliqueCoverable G (Fintype.card V - k) := by
  classical
  let Mverts : Finset V := Finset.univ.image f ∪ Finset.univ.image g
  let I : Finset V := Finset.univ \ Mverts
  have hMcard : Mverts.card = 2 * k := card_matching_verts hf hg hfg
  have hMle : 2 * k ≤ Fintype.card V := hMcard ▸ Mverts.card_le_univ
  have hIcard : I.card = Fintype.card V - 2 * k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hMcard]
  have hsum : Fintype.card (Fin k ⊕ {v // v ∈ I}) = Fintype.card V - k := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hIcard]
    omega
  rw [isCliqueCoverable_iff_compl_colorable]
  let c : V → Fin k ⊕ {v // v ∈ I} := fun v =>
    if h1 : ∃ i, f i = v then Sum.inl h1.choose
    else if h2 : ∃ i, g i = v then Sum.inl h2.choose
    else Sum.inr ⟨v, by
      simp only [I, Mverts, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        Finset.mem_image, true_and, not_or, not_exists]
      exact ⟨fun i hi => h1 ⟨i, hi⟩, fun i hi => h2 ⟨i, hi⟩⟩⟩
  have hc : ∀ {u v : V}, Gᶜ.Adj u v → c u ≠ c v := by
    intro u v huv hEq
    have hne : u ≠ v := huv.1
    have hna : ¬ G.Adj u v := huv.2
    by_cases hu1 : ∃ i, f i = u <;> by_cases hv1 : ∃ i, f i = v
    · simp only [c, hu1, hv1, ↓reduceDIte] at hEq
      have hi : hu1.choose = hv1.choose := Sum.inl.inj hEq
      exact hne (hu1.choose_spec.symm.trans (by rw [hi, hv1.choose_spec]))
    · by_cases hv2 : ∃ i, g i = v
      · simp only [c, hu1, hv1, hv2, ↓reduceDIte] at hEq
        have hi : hu1.choose = hv2.choose := Sum.inl.inj hEq
        have hadj' := hadj hu1.choose
        rw [hu1.choose_spec, hi, hv2.choose_spec] at hadj'
        exact hna hadj'
      · simp only [c, hu1, hv1, hv2, ↓reduceDIte] at hEq
        exact Sum.inl_ne_inr hEq
    · by_cases hu2 : ∃ i, g i = u
      · simp only [c, hu1, hu2, hv1, ↓reduceDIte] at hEq
        have hi : hu2.choose = hv1.choose := Sum.inl.inj hEq
        have hadj' := (hadj hu2.choose).symm
        rw [hu2.choose_spec, hi, hv1.choose_spec] at hadj'
        exact hna hadj'
      · simp only [c, hu1, hu2, hv1, ↓reduceDIte] at hEq
        exact Sum.inr_ne_inl hEq
    · by_cases hu2 : ∃ i, g i = u <;> by_cases hv2 : ∃ i, g i = v
      · simp only [c, hu1, hu2, hv1, hv2, ↓reduceDIte] at hEq
        have hi : hu2.choose = hv2.choose := Sum.inl.inj hEq
        exact hne (hu2.choose_spec.symm.trans (by rw [hi, hv2.choose_spec]))
      · simp only [c, hu1, hu2, hv1, hv2, ↓reduceDIte] at hEq
        exact Sum.inl_ne_inr hEq
      · simp only [c, hu1, hu2, hv1, hv2, ↓reduceDIte] at hEq
        exact Sum.inr_ne_inl hEq
      · simp only [c, hu1, hu2, hv1, hv2, ↓reduceDIte] at hEq
        exact hne (congrArg Subtype.val (Sum.inr.inj hEq))
  let eqv := Fintype.equivFinOfCardEq hsum
  exact ⟨SimpleGraph.Coloring.mk (fun v => eqv (c v)) fun huv h =>
    hc huv (eqv.injective h)⟩

/-- Complement version of `obs:structure-guarantee`: every finite graph `G` admits a clique cover
of size at most `G.indepNum + matchingNum G`. -/
theorem isCliqueCoverable_indepNum_add_matchingNum {V : Type*} [Finite V]
    (G : SimpleGraph V) : IsCliqueCoverable G (G.indepNum + matchingNum G) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ := exists_max_matching_pairs G
  have hcov : IsCliqueCoverable G (Fintype.card V - matchingNum G) :=
    isCliqueCoverable_of_matching_pairs hf hg hfg hadj
  let Mverts : Finset V := Finset.univ.image f ∪ Finset.univ.image g
  let I : Finset V := Finset.univ \ Mverts
  have hMcard : Mverts.card = 2 * matchingNum G := card_matching_verts hf hg hfg
  have hIindep : G.IsIndepSet (I : Set V) := isIndepSet_compl_matching_verts hf hg hfg hadj
  have hIle : I.card ≤ G.indepNum := hIindep.card_le_indepNum
  have hIcard : I.card = Fintype.card V - 2 * matchingNum G := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hMcard]
  have hMle : 2 * matchingNum G ≤ Fintype.card V := hMcard ▸ Mverts.card_le_univ
  refine hcov.mono ?_
  omega

/-- **Observation (`obs:structure-guarantee`, `main.tex:224-238`)**: every finite graph `G` admits
a proper coloring using at most `ω(G) + μ(Gᶜ)` colors. -/
theorem colorable_cliqueNum_add_compl_matchingNum {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.Colorable (G.cliqueNum + matchingNum Gᶜ) := by
  have h := isCliqueCoverable_indepNum_add_matchingNum Gᶜ
  rwa [SimpleGraph.indepNum_compl, isCliqueCoverable_iff_compl_colorable, compl_compl] at h

/-- Complement version of `main.tex:240-243`: for any finite graph `G`,
`α(G) + μ(G) ≤ |V(G)|`. -/
theorem indepNum_add_matchingNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepNum + matchingNum G ≤ Fintype.card V := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ := exists_max_matching_pairs G
  have houtside : ∀ i : Fin (matchingNum G), f i ∉ I ∨ g i ∉ I := by
    intro i
    by_contra h
    push Not at h
    exact hI.isIndepSet h.1 h.2 (hfg i i) (hadj i)
  let pick : Fin (matchingNum G) → V := fun i => if f i ∈ I then g i else f i
  have hpick_not : ∀ i, pick i ∉ I := by
    intro i
    dsimp only [pick]
    split_ifs with h
    · exact (houtside i).resolve_left (not_not.mpr h)
    · exact h
  have hpick_inj : Function.Injective pick := by
    intro i j hij
    dsimp only [pick] at hij
    split_ifs at hij with hi hj hj'
    · exact hg hij
    · exact absurd hij.symm (hfg j i)
    · exact absurd hij (hfg i j)
    · exact hf hij
  have hdisj : Disjoint I (Finset.univ.image pick) := by
    rw [Finset.disjoint_right]
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact hpick_not i
  have hcard : (I ∪ Finset.univ.image pick).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hI.card_eq,
    Finset.card_image_of_injective _ hpick_inj, Finset.card_fin] at hcard
  exact hcard

/-- **Inline bound (`main.tex:240-243`)**: for every finite graph `G` on `n` vertices,
`ω(G) + μ(Gᶜ) ≤ n`, so the structural guarantee of `obs:structure-guarantee` is at least as
strong as the trivial `n`-color guarantee. -/
theorem cliqueNum_add_compl_matchingNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.cliqueNum + matchingNum Gᶜ ≤ Fintype.card V := by
  simpa only [SimpleGraph.indepNum_compl] using indepNum_add_matchingNum_le_card Gᶜ

/-! ### Triangle Packings, Modulators, and Claim (`claim:ineq`) -/

section TrianglePacking

variable {V : Type*}

/-- A collection `T` of subsets of `V` is a **triangle packing** (`K₃`-packing) in `G` if every
`t ∈ T` is a `3`-clique in `G` and distinct triangles in `T` are vertex-disjoint. -/
@[expose] def IsTrianglePacking (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).Pairwise Disjoint

/-- A triangle packing `T` is **maximal** if deleting the union of its triangles leaves a
`K₃`-free graph. -/
@[expose] def IsMaximalTrianglePacking [DecidableEq V] (G : SimpleGraph V)
    (T : Finset (Finset V)) : Prop :=
  IsTrianglePacking G T ∧ (G.induce (T.biUnion id : Set V)ᶜ).CliqueFree 3

/-- The vertex union of a triangle packing `T` has cardinality `3 * T.card`. -/
lemma IsTrianglePacking.card_biUnion [DecidableEq V] {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : IsTrianglePacking G T) : (T.biUnion id).card = 3 * T.card := by
  rw [Finset.card_biUnion (t := id) (fun t₁ ht₁ t₂ ht₂ hne => hT.2 ht₁ ht₂ hne)]
  calc ∑ t ∈ T, t.card = ∑ _t ∈ T, 3 := Finset.sum_congr rfl fun t ht => (hT.1 t ht).card_eq
    _ = 3 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- A sub-collection of a triangle packing is again a triangle packing. -/
lemma IsTrianglePacking.subset {G : SimpleGraph V} {T T' : Finset (Finset V)}
    (hT : IsTrianglePacking G T) (hsub : T' ⊆ T) : IsTrianglePacking G T' :=
  ⟨fun t ht => hT.1 t (hsub ht), hT.2.mono hsub⟩

/-- A maximal triangle packing yields a `K₃`-free modulator of size `3 * T.card`. -/
lemma IsMaximalTrianglePacking.isK3FreeModulator [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Finset V)} (hT : IsMaximalTrianglePacking G T) :
    IsK3FreeModulator G (T.biUnion id : Set V) :=
  hT.2

/-- Given a triangle packing `T` covering `S = T.biUnion id` and a `μ`-edge matching `(f, g)` in
`G[Sᶜ]`, the triangles in `T`, the edges of `(f, g)`, and the remaining unmatched singletons
form a clique cover of `G` of size `Fintype.card V - 2 * T.card - μ`
(equivalently `T.card + μ + (|Sᶜ| - 2 * μ)`). -/
theorem isCliqueCoverable_of_trianglePacking_and_matching [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {T : Finset (Finset V)} (hT : IsTrianglePacking G T) {μ : ℕ}
    {f g : Fin μ → {v : V // v ∉ T.biUnion id}} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j)
    (hadj : ∀ i, (G.induce (T.biUnion id : Set V)ᶜ).Adj (f i) (g i)) :
    IsCliqueCoverable G (Fintype.card V - 2 * T.card - μ) := by
  classical
  let S : Finset V := T.biUnion id
  have hScard : S.card = 3 * T.card := hT.card_biUnion
  let fV : Fin μ → V := fun i => (f i).1
  let gV : Fin μ → V := fun i => (g i).1
  have hfV : Function.Injective fV := Subtype.val_injective.comp hf
  have hgV : Function.Injective gV := Subtype.val_injective.comp hg
  have hfgV : ∀ i j, fV i ≠ gV j := fun i j h => hfg i j (Subtype.ext h)
  let Mverts : Finset V := Finset.univ.image fV ∪ Finset.univ.image gV
  have hMcard : Mverts.card = 2 * μ := card_matching_verts hfV hgV hfgV
  have hSMdisj : Disjoint S Mverts := by
    rw [Finset.disjoint_right]
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv1
      exact (f i).2
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv2
      exact (g i).2
  have hSMcard : (S ∪ Mverts).card = 3 * T.card + 2 * μ := by
    rw [Finset.card_union_of_disjoint hSMdisj, hScard, hMcard]
  have hSMle : 3 * T.card + 2 * μ ≤ Fintype.card V := hSMcard ▸ (S ∪ Mverts).card_le_univ
  let I : Finset V := Finset.univ \ (S ∪ Mverts)
  have hIcard : I.card = Fintype.card V - 3 * T.card - 2 * μ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hSMcard]
    omega
  let Colors := {t // t ∈ T} ⊕ Fin μ ⊕ {v // v ∈ I}
  have hCcard : Fintype.card Colors = Fintype.card V - 2 * T.card - μ := by
    simp only [Colors, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hIcard]
    omega
  rw [isCliqueCoverable_iff_compl_colorable]
  let c : V → Colors := fun v =>
    if hS : v ∈ S then
      have hex : ∃ t ∈ T, v ∈ t := by simpa only [S, Finset.mem_biUnion, id_eq] using hS
      Sum.inl ⟨hex.choose, hex.choose_spec.1⟩
    else if h1 : ∃ i, fV i = v then Sum.inr (Sum.inl h1.choose)
    else if h2 : ∃ i, gV i = v then Sum.inr (Sum.inl h2.choose)
    else Sum.inr (Sum.inr ⟨v, by
      simp only [I, Mverts, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
        Finset.mem_image, true_and, not_or, not_exists]
      exact ⟨hS, fun i hi => h1 ⟨i, hi⟩, fun i hi => h2 ⟨i, hi⟩⟩⟩)
  have hc : ∀ {u v : V}, Gᶜ.Adj u v → c u ≠ c v := by
    intro u v huv hEq
    have hne : u ≠ v := huv.1
    have hna : ¬ G.Adj u v := huv.2
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · simp only [c, huS, hvS, ↓reduceDIte] at hEq
      have hexU : ∃ t ∈ T, u ∈ t := by simpa only [S, Finset.mem_biUnion, id_eq] using huS
      have hexV : ∃ t ∈ T, v ∈ t := by simpa only [S, Finset.mem_biUnion, id_eq] using hvS
      have hteq : hexU.choose = hexV.choose := congrArg Subtype.val (Sum.inl.inj hEq)
      have hclique := (hT.1 hexU.choose hexU.choose_spec.1).isClique
      exact hna (hclique hexU.choose_spec.2 (hteq ▸ hexV.choose_spec.2) hne)
    · simp only [c, huS, hvS, ↓reduceDIte] at hEq
      split_ifs at hEq
    · simp only [c, huS, hvS, ↓reduceDIte] at hEq
      split_ifs at hEq
    · by_cases hu1 : ∃ i, fV i = u <;> by_cases hv1 : ∃ i, fV i = v
      · simp only [c, huS, hvS, hu1, hv1, ↓reduceDIte] at hEq
        have hi : hu1.choose = hv1.choose := Sum.inl.inj (Sum.inr.inj hEq)
        exact hne (hu1.choose_spec.symm.trans (by rw [hi, hv1.choose_spec]))
      · by_cases hv2 : ∃ i, gV i = v
        · simp only [c, huS, hvS, hu1, hv1, hv2, ↓reduceDIte] at hEq
          have hi : hu1.choose = hv2.choose := Sum.inl.inj (Sum.inr.inj hEq)
          have hadj' : G.Adj (fV hu1.choose) (gV hu1.choose) := hadj hu1.choose
          rw [hu1.choose_spec, hi, hv2.choose_spec] at hadj'
          exact hna hadj'
        · simp only [c, huS, hvS, hu1, hv1, hv2, ↓reduceDIte] at hEq
          exact Sum.inl_ne_inr (Sum.inr.inj hEq)
      · by_cases hu2 : ∃ i, gV i = u
        · simp only [c, huS, hvS, hu1, hu2, hv1, ↓reduceDIte] at hEq
          have hi : hu2.choose = hv1.choose := Sum.inl.inj (Sum.inr.inj hEq)
          have hadj' : G.Adj (gV hu2.choose) (fV hu2.choose) := (hadj hu2.choose).symm
          rw [hu2.choose_spec, hi, hv1.choose_spec] at hadj'
          exact hna hadj'
        · simp only [c, huS, hvS, hu1, hu2, hv1, ↓reduceDIte] at hEq
          exact Sum.inr_ne_inl (Sum.inr.inj hEq)
      · by_cases hu2 : ∃ i, gV i = u <;> by_cases hv2 : ∃ i, gV i = v
        · simp only [c, huS, hvS, hu1, hu2, hv1, hv2, ↓reduceDIte] at hEq
          have hi : hu2.choose = hv2.choose := Sum.inl.inj (Sum.inr.inj hEq)
          exact hne (hu2.choose_spec.symm.trans (by rw [hi, hv2.choose_spec]))
        · simp only [c, huS, hvS, hu1, hu2, hv1, hv2, ↓reduceDIte] at hEq
          exact Sum.inl_ne_inr (Sum.inr.inj hEq)
        · simp only [c, huS, hvS, hu1, hu2, hv1, hv2, ↓reduceDIte] at hEq
          exact Sum.inr_ne_inl (Sum.inr.inj hEq)
        · simp only [c, huS, hvS, hu1, hu2, hv1, hv2, ↓reduceDIte] at hEq
          exact hne (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj hEq)))
  let eqv := Fintype.equivFinOfCardEq hCcard
  exact ⟨SimpleGraph.Coloring.mk (fun v => eqv (c v)) fun huv h =>
    hc huv (eqv.injective h)⟩

/-- **Dual Coloring packing lemma (`main.tex:766-770`)**: a triangle packing `T` in `G` yields a
clique cover of `G` of size `Fintype.card V - 2 * T.card`. -/
theorem isCliqueCoverable_of_trianglePacking [Fintype V] {G : SimpleGraph V}
    {T : Finset (Finset V)} (hT : IsTrianglePacking G T) :
    IsCliqueCoverable G (Fintype.card V - 2 * T.card) := by
  classical
  have h := isCliqueCoverable_of_trianglePacking_and_matching hT (μ := 0)
    (f := Fin.elim0) (g := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)
  simpa only [Nat.sub_zero] using h

/-- **Claim (`claim:ineq`, `main.tex:825-869`)**: let `T` be a packing of `2 * k` vertex-disjoint
triangles in `G` with vertex union `S` (`|S| = 6 * k`). Let `μ_out = matchingNum (G.induce Sᶜ)`
and `α_out = |Sᶜ| - 2 * μ_out` be the number of vertices in `Sᶜ` unmatched by a maximum matching
of `G[Sᶜ]`. Then `μ_out + α_out + 3 * k ≤ G.indepNum + matchingNum G` (and hence
`μ_out + α_out ≤ G.indepNum + matchingNum G - 3 * k`). -/
theorem claim_ineq [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {T : Finset (Finset V)} (hT : IsTrianglePacking G T) (hTcard : T.card = 2 * k) :
    let S : Finset V := T.biUnion id
    let μ_out : ℕ := matchingNum (G.induce (S : Set V)ᶜ)
    let α_out : ℕ := (Fintype.card V - 6 * k) - 2 * μ_out
    μ_out + α_out + 3 * k ≤ G.indepNum + matchingNum G := by
  classical
  intro S μ_out α_out
  have hScard : S.card = 6 * k := by rw [hT.card_biUnion, hTcard]; omega
  have hSle : 6 * k ≤ Fintype.card V := hScard ▸ S.card_le_univ
  have hScompl_card : Fintype.card {v : V // v ∉ S} = Fintype.card V - 6 * k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
  -- Maximum matching M_out in G[Sᶜ]
  obtain ⟨fOut, gOut, hfOut, hgOut, hfgOut, hadjOut⟩ :=
    exists_max_matching_pairs (G.induce (S : Set V)ᶜ)
  let M_out_sub : Finset {v : V // v ∉ S} := Finset.univ.image fOut ∪ Finset.univ.image gOut
  let I_sub : Finset {v : V // v ∉ S} := Finset.univ \ M_out_sub
  have hMout_card : M_out_sub.card = 2 * μ_out := card_matching_verts hfOut hgOut hfgOut
  have hMout_le : 2 * μ_out ≤ Fintype.card V - 6 * k := by
    calc 2 * μ_out = M_out_sub.card := hMout_card.symm
      _ ≤ Fintype.card {v : V // v ∉ S} := Finset.card_le_univ _
      _ = Fintype.card V - 6 * k := hScompl_card
  have hIsub_card : I_sub.card = α_out := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hScompl_card, hMout_card]
  have hIsub_indep : (G.induce (S : Set V)ᶜ).IsIndepSet (I_sub : Set {v : V // v ∉ S}) :=
    isIndepSet_compl_matching_verts hfOut hgOut hfgOut hadjOut
  let I : Finset V := I_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_card : I.card = α_out := by rw [Finset.card_map, hIsub_card]
  have hI_indep : G.IsIndepSet (I : Set V) := by
    intro u hu v hv hne huv
    simp only [I, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
      at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact hIsub_indep hu' hv' (fun h => hne (congrArg Subtype.val h)) huv
  -- Inequality (ineq:1): α_out ≤ α
  have hineq1 : α_out ≤ G.indepNum := hI_card ▸ hI_indep.card_le_indepNum
  -- Disjointness of S and I, and of (S ∪ I) and M_out endpoints
  have hSI_disj : Disjoint S I := by
    rw [Finset.disjoint_right]
    intro v hv
    obtain ⟨v', -, rfl⟩ := Finset.mem_map.mp hv
    exact v'.2
  let SI : Finset V := S ∪ I
  have hSI_card : SI.card = 6 * k + α_out := by
    rw [Finset.card_union_of_disjoint hSI_disj, hScard, hI_card]
  have hSI_Mout_disj : ∀ x ∈ SI, ∀ i : Fin μ_out, x ≠ (fOut i).1 ∧ x ≠ (gOut i).1 := by
    intro x hx i
    rcases Finset.mem_union.mp hx with hxS | hxI
    · exact ⟨fun h => (fOut i).2 (h ▸ hxS), fun h => (gOut i).2 (h ▸ hxS)⟩
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hxI
      have hv_not : v' ∉ M_out_sub := (Finset.mem_sdiff.mp hv').2
      simp only [M_out_sub, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        not_or, not_exists] at hv_not
      exact ⟨fun h => hv_not.1 i (Subtype.ext h.symm), fun h => hv_not.2 i (Subtype.ext h.symm)⟩
  -- Maximum matching M_in in G[S ∪ I]
  let μ_in : ℕ := matchingNum (G.induce (SI : Set V))
  obtain ⟨fIn, gIn, hfIn, hgIn, hfgIn, hadjIn⟩ := exists_max_matching_pairs (G.induce (SI : Set V))
  -- Combine M_in and M_out into a matching of size μ_in + μ_out in G: (ineq:2)
  let fAll : Fin (μ_in + μ_out) → V :=
    Fin.append (fun i => (fIn i).1) (fun j => (fOut j).1)
  let gAll : Fin (μ_in + μ_out) → V :=
    Fin.append (fun i => (gIn i).1) (fun j => (gOut j).1)
  have hfAll : Function.Injective fAll := by
    intro a b
    refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a <;>
      refine Fin.addCases (fun b1 => ?_) (fun b2 => ?_) b
    · intro hab
      simp only [fAll, Fin.append_left] at hab
      exact congrArg (Fin.castAdd μ_out) (hfIn (Subtype.ext hab))
    · intro hab
      simp only [fAll, Fin.append_left, Fin.append_right] at hab
      exact absurd hab (hSI_Mout_disj _ (fIn a1).2 b2).1
    · intro hab
      simp only [fAll, Fin.append_left, Fin.append_right] at hab
      exact absurd hab.symm (hSI_Mout_disj _ (fIn b1).2 a2).1
    · intro hab
      simp only [fAll, Fin.append_right] at hab
      exact congrArg (Fin.natAdd μ_in) (hfOut (Subtype.ext hab))
  have hgAll : Function.Injective gAll := by
    intro a b
    refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a <;>
      refine Fin.addCases (fun b1 => ?_) (fun b2 => ?_) b
    · intro hab
      simp only [gAll, Fin.append_left] at hab
      exact congrArg (Fin.castAdd μ_out) (hgIn (Subtype.ext hab))
    · intro hab
      simp only [gAll, Fin.append_left, Fin.append_right] at hab
      exact absurd hab (hSI_Mout_disj _ (gIn a1).2 b2).2
    · intro hab
      simp only [gAll, Fin.append_left, Fin.append_right] at hab
      exact absurd hab.symm (hSI_Mout_disj _ (gIn b1).2 a2).2
    · intro hab
      simp only [gAll, Fin.append_right] at hab
      exact congrArg (Fin.natAdd μ_in) (hgOut (Subtype.ext hab))
  have hfgAll : ∀ a b, fAll a ≠ gAll b := by
    intro a b
    refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a <;>
      refine Fin.addCases (fun b1 => ?_) (fun b2 => ?_) b
    · simp only [fAll, gAll, Fin.append_left]
      exact fun h => hfgIn a1 b1 (Subtype.ext h)
    · simp only [fAll, gAll, Fin.append_left, Fin.append_right]
      exact (hSI_Mout_disj _ (fIn a1).2 b2).2
    · simp only [fAll, gAll, Fin.append_left, Fin.append_right]
      exact Ne.symm (hSI_Mout_disj _ (gIn b1).2 a2).1
    · simp only [fAll, gAll, Fin.append_right]
      exact fun h => hfgOut a2 b2 (Subtype.ext h)
  have hadjAll : ∀ a, G.Adj (fAll a) (gAll a) := by
    intro a
    refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
    · simp only [fAll, gAll, Fin.append_left]
      exact hadjIn a1
    · simp only [fAll, gAll, Fin.append_right]
      exact hadjOut a2
  have hineq2 : μ_in + μ_out ≤ matchingNum G :=
    le_matchingNum_iff_exists_pairs.mpr ⟨fAll, gAll, hfAll, hgAll, hfgAll, hadjAll⟩
  -- Unmatched vertices in G[S ∪ I] form an independent set of size α_out + 6k - 2 μ_in: (ineq:3)
  let M_in_sub : Finset {v : V // v ∈ SI} := Finset.univ.image fIn ∪ Finset.univ.image gIn
  let J_sub : Finset {v : V // v ∈ SI} := Finset.univ \ M_in_sub
  have hMin_card : M_in_sub.card = 2 * μ_in := card_matching_verts hfIn hgIn hfgIn
  have hMin_le : 2 * μ_in ≤ 6 * k + α_out := by
    calc 2 * μ_in = M_in_sub.card := hMin_card.symm
      _ ≤ Fintype.card {v : V // v ∈ SI} := Finset.card_le_univ _
      _ = 6 * k + α_out := by rw [Fintype.card_coe, hSI_card]
  have hJsub_indep : (G.induce (SI : Set V)).IsIndepSet (J_sub : Set {v : V // v ∈ SI}) :=
    isIndepSet_compl_matching_verts hfIn hgIn hfgIn hadjIn
  let J : Finset V := J_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJ_card : J.card = 6 * k + α_out - 2 * μ_in := by
    rw [Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_coe, hSI_card, hMin_card]
  have hJ_indep : G.IsIndepSet (J : Set V) := by
    intro u hu v hv hne huv
    simp only [J, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
      at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact hJsub_indep hu' hv' (fun h => hne (congrArg Subtype.val h)) huv
  have hineq3 : 6 * k + α_out - 2 * μ_in ≤ G.indepNum := hJ_card ▸ hJ_indep.card_le_indepNum
  -- Combine (ineq:1), (ineq:2), (ineq:3)
  omega

/-- **Stronger-guarantee packing corollary (`main.tex:871-879`)**: if `G` contains at least `2 * k`
vertex-disjoint triangles, then `G` admits a clique cover of size at most
`G.indepNum + matchingNum G - k`. -/
theorem isCliqueCoverable_of_trianglePacking_ge_two_mul [Finite V]
    {G : SimpleGraph V} {k : ℕ} {T : Finset (Finset V)} (hT : IsTrianglePacking G T)
    (hk : 2 * k ≤ T.card) :
    IsCliqueCoverable G (G.indepNum + matchingNum G - k) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hk
  have hT' : IsTrianglePacking G T' := hT.subset hT'sub
  let S : Finset V := T'.biUnion id
  have hScard : S.card = 6 * k := by rw [hT'.card_biUnion, hT'card]; omega
  have hSle : 6 * k ≤ Fintype.card V := hScard ▸ S.card_le_univ
  let μ_out : ℕ := matchingNum (G.induce (S : Set V)ᶜ)
  obtain ⟨fOut, gOut, hfOut, hgOut, hfgOut, hadjOut⟩ :=
    exists_max_matching_pairs (G.induce (S : Set V)ᶜ)
  have hMout_le : 2 * μ_out ≤ Fintype.card V - 6 * k := by
    have hcard := card_matching_verts hfOut hgOut hfgOut
    have hle : (Finset.univ.image fOut ∪ Finset.univ.image gOut).card ≤
        Fintype.card {v : V // v ∉ S} := Finset.card_le_univ _
    rw [hcard, Fintype.card_subtype_compl, Fintype.card_coe, hScard] at hle
    exact hle
  have hineq : μ_out + ((Fintype.card V - 6 * k) - 2 * μ_out) + 3 * k ≤
      G.indepNum + matchingNum G := claim_ineq hT' hT'card
  have hcov : IsCliqueCoverable G (Fintype.card V - 2 * (2 * k) - μ_out) := by
    have h := isCliqueCoverable_of_trianglePacking_and_matching hT' hfOut hgOut hfgOut hadjOut
    rwa [hT'card] at h
  refine hcov.mono ?_
  omega

/-- Complement version of the stronger-guarantee packing corollary: if `Gᶜ` contains at least
`2 * k` vertex-disjoint triangles (i.e., `G` contains at least `2 * k` vertex-disjoint
co-triangles `K₃ᶜ`), then `G` is `(G.cliqueNum + matchingNum Gᶜ - k)`-colorable. -/
theorem colorable_of_compl_trianglePacking_ge_two_mul [Finite V]
    {G : SimpleGraph V} {k : ℕ} {T : Finset (Finset V)} (hT : IsTrianglePacking Gᶜ T)
    (hk : 2 * k ≤ T.card) :
    G.Colorable (G.cliqueNum + matchingNum Gᶜ - k) := by
  have h := isCliqueCoverable_of_trianglePacking_ge_two_mul hT hk
  rwa [SimpleGraph.indepNum_compl, isCliqueCoverable_iff_compl_colorable, compl_compl] at h

end TrianglePacking

end Papers.arxiv_2509_12347
