module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866v1, https://arxiv.org/abs/2506.11866v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd

/-!
# Chromatic-to-Minimum-Degree and Edge-Density Reductions for Oriented Graphs

This module formalizes under standard Lean axioms the chromatic-number reduction used to deduce
antipath containment in high-chromatic oriented graphs from edge-density antipath bounds, working on
arbitrary (possibly infinite) vertex types `V` without finiteness or decidability restrictions:

1. **De Bruijn–Erdős compactness for `k`-colorability**: via Tychonoff compactness on the product
   space `V → Fin k` equipped with the discrete topology on `Fin k`, an arbitrary simple graph
   `H : SimpleGraph V` is `k`-colorable if and only if every finite induced subgraph
   `H.induce (S : Set V)` (`S : Finset V`) is `k`-colorable, and `H.chromaticNumber` equals the
   supremum of `(H.induce (S : Set V)).chromaticNumber` over all `S : Finset V`.
2. **Finite critical induced subgraphs of high minimum degree**: whenever `¬ H.Colorable k`, a
   cardinality-minimal non-`k`-colorable finite vertex subset `S : Finset V` is nonempty, has at
   least `k + 1` vertices, and satisfies `k ≤ ((H.induce (S : Set V)).neighborSet x).ncard` at
   every `x : (S : Set V)`. Consequently, any simple graph with chromatic number at least `m`
   (`1 ≤ m`) contains a finite induced subgraph on at least `m` vertices of minimum degree at
   least `m - 1`.
3. **Oriented-graph chromaticity and arc-density extraction**: defining `IsChromaticOriented G m`
   for oriented graphs whose underlying simple graph `G.toSimpleGraphInclusive` has chromatic
   number `m`, and proving that every oriented graph `G` with
   `(m : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber` (`1 ≤ m`) admits a nonempty finite
   induced oriented subgraph `G.induce (S : Set V)` satisfying
   `(m - 1) * Fintype.card (S : Set V) ≤ 2 * (G.induce (S : Set V)).arcCount`, together with the
   strict real arc-density corollary when `2 * c + 1 < (m : ℝ)`, and finite and infinite
   non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2506_11866.colorable_iff_forall_finset_induce_colorable`
- `Papers.arxiv_2506_11866.exists_finset_not_colorable_of_not_colorable`
- `Papers.arxiv_2506_11866.chromaticNumber_eq_iSup_finset_induce`
- `Papers.arxiv_2506_11866.exists_finset_induce_minDegree_ge_of_not_colorable`
- `Papers.arxiv_2506_11866.exists_finset_induce_minDegree_ge_of_le_chromaticNumber`
- `Papers.arxiv_2506_11866.IsChromaticOriented`
- `Papers.arxiv_2506_11866.toSimpleGraphInclusive_induce`
- `Papers.arxiv_2506_11866.totalDegree_eq_ncard_neighborSet_toSimpleGraphInclusive`
- `Papers.arxiv_2506_11866.exists_finset_induce_totalDegree_ge_of_not_colorable`
- `Papers.arxiv_2506_11866.exists_finset_induce_arcCount_ge_of_chromaticNumber`
- `Papers.arxiv_2506_11866.exists_finset_induce_arcCount_gt_of_chromaticNumber`

## Source correspondence

- `new_main.tex`:
  - Section 1, definition preceding Conjecture 6 (line 104): `IsChromaticOriented`,
    `isChromaticOriented_def`, `isChromaticOriented_iff`.
  - Section 1, minimum-degree and edge-count reduction between Conjecture 6 and Corollary 7
    (lines 110–114): `exists_finset_not_colorable_of_not_colorable`,
    `exists_finset_induce_minDegree_ge_of_not_colorable`,
    `exists_finset_induce_minDegree_ge_of_le_chromaticNumber`,
    `exists_finset_induce_arcCount_ge_of_chromaticNumber`,
    `exists_finset_induce_arcCount_gt_of_chromaticNumber`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2506_11866

/-! ### Section 1: De Bruijn–Erdős Compactness for `k`-Colorability -/

section Compactness

/-- Restricting a `k`-colorable simple graph to any vertex subset preserves `k`-colorability. -/
theorem colorable_induce {V : Type*} {H : SimpleGraph V} {k : ℕ} (hc : H.Colorable k)
    (T : Set V) : (H.induce T).Colorable k :=
  hc.of_hom (SimpleGraph.Embedding.induce T).toHom

/-- **De Bruijn–Erdős compactness theorem for `k`-colorability**: a simple graph `H` on an
arbitrary (possibly infinite) vertex type `V` is `k`-colorable if and only if every finite induced
subgraph `H.induce (S : Set V)` (`S : Finset V`) is `k`-colorable. -/
theorem colorable_iff_forall_finset_induce_colorable {V : Type*} (H : SimpleGraph V) (k : ℕ) :
    H.Colorable k ↔ ∀ S : Finset V, (H.induce (S : Set V)).Colorable k := by
  refine ⟨fun hc S ↦ colorable_induce hc (S : Set V), fun hfin ↦ ?_⟩
  cases k with
  | zero =>
    rcases isEmpty_or_nonempty V with hE | hne
    · exact SimpleGraph.Colorable.of_isEmpty 0
    · obtain ⟨v⟩ := hne
      have hEmpty : IsEmpty (({v} : Finset V) : Set V) := by
        rw [← SimpleGraph.colorable_zero_iff (G := H.induce (({v} : Finset V) : Set V))]
        exact hfin ({v} : Finset V)
      exact (hEmpty.false ⟨v, by simp⟩).elim
  | succ m =>
    classical
    let _ : TopologicalSpace (Fin (m + 1)) := ⊥
    have hdisc : DiscreteTopology (Fin (m + 1)) := ⟨rfl⟩
    let Edge := {p : V × V // H.Adj p.1 p.2}
    let validSet : Edge → Set (V → Fin (m + 1)) := fun e ↦ {f | f e.1.1 ≠ f e.1.2}
    have hclosed : ∀ e : Edge, IsClosed (validSet e) := fun e ↦ by
      have hcont : Continuous (fun f : V → Fin (m + 1) ↦ (f e.1.1, f e.1.2)) :=
        (continuous_apply e.1.1).prodMk (continuous_apply e.1.2)
      exact (isClosed_discrete {q : Fin (m + 1) × Fin (m + 1) | q.1 ≠ q.2}).preimage hcont
    have hfip : ∀ F : Finset Edge, (⋂ e ∈ F, validSet e).Nonempty := fun F ↦ by
      let S : Finset V := F.biUnion fun e ↦ ({e.1.1, e.1.2} : Finset V)
      obtain ⟨c⟩ := hfin S
      let f : V → Fin (m + 1) := fun v ↦ if hv : v ∈ S then c ⟨v, hv⟩ else 0
      refine ⟨f, Set.mem_iInter₂.mpr fun e heF ↦ ?_⟩
      have he1 : e.1.1 ∈ S := Finset.mem_biUnion.mpr ⟨e, heF, by simp⟩
      have he2 : e.1.2 ∈ S := Finset.mem_biUnion.mpr ⟨e, heF, by simp⟩
      change f e.1.1 ≠ f e.1.2
      simp only [f, he1, he2, ↓reduceDIte]
      exact c.valid e.2
    obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hclosed hfip
    exact ⟨SimpleGraph.Coloring.mk f fun {u v} huv ↦ Set.mem_iInter.mp hf ⟨(u, v), huv⟩⟩

/-- Contrapositive of De Bruijn–Erdős compactness: if an arbitrary simple graph `H` is not
`k`-colorable, then some finite induced subgraph `H.induce (S : Set V)` is already not
`k`-colorable. -/
theorem exists_finset_not_colorable_of_not_colorable {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (hnc : ¬ H.Colorable k) :
    ∃ S : Finset V, ¬ (H.induce (S : Set V)).Colorable k := by
  contrapose! hnc
  exact (colorable_iff_forall_finset_induce_colorable H k).mpr hnc

/-- The chromatic number of any simple graph `H` equals the supremum of the chromatic numbers of
its finite induced subgraphs. -/
theorem chromaticNumber_eq_iSup_finset_induce {V : Type*} (H : SimpleGraph V) :
    H.chromaticNumber = ⨆ S : Finset V, (H.induce (S : Set V)).chromaticNumber := by
  apply le_antisymm
  · by_cases htop : (⨆ S : Finset V, (H.induce (S : Set V)).chromaticNumber) = ⊤
    · rw [htop]
      exact le_top
    · lift (⨆ S : Finset V, (H.induce (S : Set V)).chromaticNumber) to ℕ using htop with k hk
      rw [SimpleGraph.chromaticNumber_le_iff_colorable,
        colorable_iff_forall_finset_induce_colorable]
      intro S
      rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
      exact le_iSup (fun T : Finset V ↦ (H.induce (T : Set V)).chromaticNumber) S |>.trans hk.ge
  · exact iSup_le fun S ↦
      SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Embedding.induce (S : Set V)).toHom

end Compactness

/-! ### Section 2: Finite Critical Induced Subgraphs and Minimum-Degree Bounds -/

section CriticalMinDegree

/-- Extending a `k`-coloring from `S.erase x.1` to `S` when `x` has strictly fewer than `k`
neighbors in `H.induce (S : Set V)`. -/
private theorem colorable_induce_of_erase_of_ncard_neighborSet_lt {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} {k : ℕ} (x : ↑(S : Set V))
    (hcol : (H.induce ((S.erase x.1 : Finset V) : Set V)).Colorable k)
    (hlt : ((H.induce (S : Set V)).neighborSet x).ncard < k) :
    (H.induce (S : Set V)).Colorable k := by
  classical
  obtain ⟨c'⟩ := hcol
  let S' : Finset V := S.erase x.1
  let nbrs : Finset ↑(S' : Set V) := Finset.univ.filter fun y : ↑(S' : Set V) ↦ H.Adj x.1 y.1
  let used : Finset (Fin k) := nbrs.image c'
  have hnbrs_le : #nbrs ≤ ((H.induce (S : Set V)).neighborSet x).ncard := by
    let emb : ↑(S' : Set V) ↪ ↑(S : Set V) :=
      { toFun := fun y ↦ ⟨y.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp y.2))⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↑(S : Set V) → V) h) }
    have hcard_eq : #nbrs = (emb '' (nbrs : Set ↑(S' : Set V))).ncard := by
      rw [Set.ncard_image_of_injective _ emb.injective, Set.ncard_coe_finset]
    rw [hcard_eq]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨y, hy, rfl⟩
    have hy' : H.Adj x.1 y.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    exact hy'
  have hused_lt : #used < #(Finset.univ : Finset (Fin k)) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt (hnbrs_le.trans_lt hlt)
  obtain ⟨col, -, hcol_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  let f : ↑(S : Set V) → Fin k := fun z ↦
    if hz : z.1 = x.1 then col
    else c' ⟨z.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hz, Finset.mem_coe.mp z.2⟩)⟩
  refine ⟨SimpleGraph.Coloring.mk f fun {u v} huv ↦ ?_⟩
  have huvH : H.Adj u.1 v.1 := huv
  dsimp only [f]
  split_ifs with hu hv hv
  · exact absurd (hu.trans hv.symm) (H.ne_of_adj huvH)
  · intro heq
    apply hcol_notMem
    have hxvy : H.Adj x.1 v.1 := by simpa [hu] using huvH
    exact Finset.mem_image.mpr ⟨⟨v.1, Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨hv, Finset.mem_coe.mp v.2⟩)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxvy⟩, heq.symm⟩
  · intro heq
    apply hcol_notMem
    have hxuy : H.Adj x.1 u.1 := by simpa [hv] using huvH.symm
    exact Finset.mem_image.mpr ⟨⟨u.1, Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨hu, Finset.mem_coe.mp u.2⟩)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxuy⟩, heq⟩
  · exact c'.valid huvH

/-- Every non-`k`-colorable simple graph `H` on an arbitrary vertex type `V` contains a nonempty
finite vertex subset `S : Finset V` of size at least `k + 1` whose induced subgraph has degree at
least `k` at every vertex `x : (S : Set V)`. -/
theorem exists_finset_induce_minDegree_ge_of_not_colorable {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (hnc : ¬ H.Colorable k) :
    ∃ S : Finset V, S.Nonempty ∧ k + 1 ≤ Fintype.card (S : Set V) ∧
      ∀ x : (S : Set V), k ≤ ((H.induce (S : Set V)).neighborSet x).ncard := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_not_colorable_of_not_colorable hnc
  have hex : ∃ n : ℕ, ∃ S : Finset V, #S = n ∧ ¬ (H.induce (S : Set V)).Colorable k :=
    ⟨#S₀, S₀, rfl, hS₀⟩
  obtain ⟨S, hScard, hSnc⟩ := Nat.find_spec hex
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    rw [hEmpty] at hSnc
    let _ : IsEmpty ((∅ : Finset V) : Set V) := ⟨fun y ↦ by simpa using y.2⟩
    exact hSnc (SimpleGraph.Colorable.of_isEmpty k)
  have hdeg : ∀ x : ↑(S : Set V), k ≤ ((H.induce (S : Set V)).neighborSet x).ncard := by
    intro x
    by_contra! hlt
    have hxS : x.1 ∈ S := Finset.mem_coe.mp x.2
    have herase_lt : #(S.erase x.1) < Nat.find hex := by
      rw [← hScard]
      exact Finset.card_erase_lt_of_mem hxS
    have hcol' : (H.induce ((S.erase x.1 : Finset V) : Set V)).Colorable k := by
      by_contra hnc'
      exact Nat.find_min hex herase_lt ⟨S.erase x.1, rfl, hnc'⟩
    exact hSnc (colorable_induce_of_erase_of_ncard_neighborSet_lt x hcol' hlt)
  rcases hSne with ⟨v₀, hv₀⟩
  let x₀ : ↑(S : Set V) := ⟨v₀, Finset.mem_coe.mpr hv₀⟩
  have hsub : (H.induce (S : Set V)).neighborSet x₀ ⊆ (Set.univ : Set ↑(S : Set V)) \ {x₀} :=
    fun y hy ↦ ⟨Set.mem_univ y, fun heq ↦ (H.induce (S : Set V)).ne_of_adj hy heq.symm⟩
  have hncard_lt : ((H.induce (S : Set V)).neighborSet x₀).ncard + 1 ≤
      Fintype.card (S : Set V) := by
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x₀), Set.ncard_univ,
      Nat.card_eq_fintype_card] at hle
    have hpos : 1 ≤ Fintype.card (S : Set V) := Fintype.card_pos_iff.mpr ⟨x₀⟩
    omega
  exact ⟨S, ⟨v₀, hv₀⟩, (Nat.add_le_add_right (hdeg x₀) 1).trans hncard_lt, hdeg⟩

/-- Every simple graph `H` with chromatic number at least `m` (`1 ≤ m`) is not `(m - 1)`-colorable.
-/
theorem not_colorable_pred_of_le_chromaticNumber {V : Type*} {H : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) (hchi : (m : ℕ∞) ≤ H.chromaticNumber) :
    ¬ H.Colorable (m - 1) := by
  intro hc
  have hle : (m : ℕ∞) ≤ ((m - 1 : ℕ) : ℕ∞) := hchi.trans hc.chromaticNumber_le
  have hnat : m ≤ m - 1 := Nat.cast_le.mp hle
  omega

/-- Every simple graph `H` with chromatic number at least `m` (`1 ≤ m`) contains a nonempty finite
induced subgraph on at least `m` vertices of minimum degree at least `m - 1`. -/
theorem exists_finset_induce_minDegree_ge_of_le_chromaticNumber {V : Type*} {H : SimpleGraph V}
    {m : ℕ} (hm : 1 ≤ m) (hchi : (m : ℕ∞) ≤ H.chromaticNumber) :
    ∃ S : Finset V, S.Nonempty ∧ m ≤ Fintype.card (S : Set V) ∧
      ∀ x : (S : Set V), m - 1 ≤ ((H.induce (S : Set V)).neighborSet x).ncard := by
  obtain ⟨S, hSne, hcard, hdeg⟩ :=
    exists_finset_induce_minDegree_ge_of_not_colorable
      (not_colorable_pred_of_le_chromaticNumber hm hchi)
  exact ⟨S, hSne, by omega, hdeg⟩

end CriticalMinDegree

/-! ### Section 3: Oriented-Graph Chromaticity and Arc-Density Extraction -/

section OrientedChromaticReduction

/-- An oriented graph `G` is **`m`-chromatic** if `G` is oriented (asymmetric) and its underlying
undirected simple graph `G.toSimpleGraphInclusive` has chromatic number `m`. -/
def IsChromaticOriented {V : Type*} (G : Digraph V) (m : ℕ) : Prop :=
  G.IsOriented ∧ G.toSimpleGraphInclusive.chromaticNumber = (m : ℕ∞)

/-- Definitional unfolding of `IsChromaticOriented`. -/
lemma isChromaticOriented_def {V : Type*} (G : Digraph V) (m : ℕ) :
    IsChromaticOriented G m =
      (G.IsOriented ∧ G.toSimpleGraphInclusive.chromaticNumber = (m : ℕ∞)) := rfl

/-- Logical characterization of `IsChromaticOriented`. -/
@[grind =] theorem isChromaticOriented_iff {V : Type*} {G : Digraph V} {m : ℕ} :
    IsChromaticOriented G m ↔
      G.IsOriented ∧ G.toSimpleGraphInclusive.chromaticNumber = (m : ℕ∞) := .rfl

/-- Arc reversal preserves and reflects `m`-chromaticity of an oriented graph. -/
@[simp, grind =] theorem isChromaticOriented_reverse_iff {V : Type*} {G : Digraph V} {m : ℕ} :
    IsChromaticOriented G.reverse m ↔ IsChromaticOriented G m := by
  simp [isChromaticOriented_iff]

/-- Taking the inclusive underlying simple graph commutes with inducing on a vertex subset `S`. -/
@[simp] theorem toSimpleGraphInclusive_induce {V : Type*} (G : Digraph V) (S : Set V) :
    (G.induce S).toSimpleGraphInclusive = G.toSimpleGraphInclusive.induce S := by
  ext x y
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Subtype.ext_iff]

/-- In a finite oriented digraph `D`, the total degree `outDegree + inDegree` of every vertex `u`
equals the cardinality of its neighborhood in `D.toSimpleGraphInclusive`. -/
theorem totalDegree_eq_ncard_neighborSet_toSimpleGraphInclusive {U : Type*} [Fintype U]
    {D : Digraph U} (hD : D.IsOriented) (u : U) :
    D.totalDegree u = (D.toSimpleGraphInclusive.neighborSet u).ncard := by
  classical
  have horient : D.IsOrientationOf D.toSimpleGraphInclusive := ⟨hD, rfl⟩
  rw [Digraph.totalDegree_def, horient.outDegree_add_inDegree u,
    ← D.toSimpleGraphInclusive.card_neighborFinset_eq_degree,
    ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]

/-- If the underlying simple graph of an oriented graph `G` on an arbitrary vertex type `V` is not
`k`-colorable, then `G` contains a nonempty finite vertex subset `S : Finset V` of size at least
`k + 1` whose induced oriented subgraph has total degree at least `k` at every vertex. -/
theorem exists_finset_induce_totalDegree_ge_of_not_colorable {V : Type*} {G : Digraph V}
    (hG : G.IsOriented) {k : ℕ} (hnc : ¬ G.toSimpleGraphInclusive.Colorable k) :
    ∃ S : Finset V, S.Nonempty ∧ k + 1 ≤ Fintype.card (S : Set V) ∧
      ∀ x : (S : Set V), k ≤ (G.induce (S : Set V)).totalDegree x := by
  obtain ⟨S, hSne, hcard, hdeg⟩ := exists_finset_induce_minDegree_ge_of_not_colorable hnc
  refine ⟨S, hSne, hcard, fun x ↦ ?_⟩
  rw [totalDegree_eq_ncard_neighborSet_toSimpleGraphInclusive (hG.induce (S : Set V)) x,
    toSimpleGraphInclusive_induce]
  exact hdeg x

/-- If the underlying simple graph of an oriented graph `G` on an arbitrary vertex type `V` is not
`k`-colorable, then `G` contains a nonempty finite induced subgraph on at least `k + 1` vertices
satisfying `k * Fintype.card (S : Set V) ≤ 2 * (G.induce (S : Set V)).arcCount`. -/
theorem exists_finset_induce_arcCount_ge_of_not_colorable {V : Type*} {G : Digraph V}
    (hG : G.IsOriented) {k : ℕ} (hnc : ¬ G.toSimpleGraphInclusive.Colorable k) :
    ∃ S : Finset V, S.Nonempty ∧ k + 1 ≤ Fintype.card (S : Set V) ∧
      k * Fintype.card (S : Set V) ≤ 2 * (G.induce (S : Set V)).arcCount := by
  obtain ⟨S, hSne, hcard, hdeg⟩ := exists_finset_induce_totalDegree_ge_of_not_colorable hG hnc
  refine ⟨S, hSne, hcard, ?_⟩
  let G' := G.induce (S : Set V)
  calc
    k * Fintype.card (S : Set V)
        = ∑ _x : (S : Set V), k := by simp [Nat.mul_comm]
    _ ≤ ∑ x : (S : Set V), G'.totalDegree x := Finset.sum_le_sum fun x _ ↦ hdeg x
    _ = ∑ x : (S : Set V), G'.outDegree x + ∑ x : (S : Set V), G'.inDegree x := by
        simp_rw [Digraph.totalDegree_def]
        exact Finset.sum_add_distrib
    _ = G'.arcCount + G'.arcCount := by
        rw [G'.sum_outDegree_eq_arcCount, G'.sum_inDegree_eq_arcCount]
    _ = 2 * G'.arcCount := (two_mul G'.arcCount).symm

/-- **Chromatic-to-arc-density reduction for oriented graphs**: every oriented graph `G` on an
arbitrary (possibly infinite) vertex type `V` with
`(m : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber` (`1 ≤ m`) contains a nonempty finite vertex
subset `S : Finset V` of size at least `m` such that
`(m - 1) * Fintype.card (S : Set V) ≤ 2 * (G.induce (S : Set V)).arcCount`. -/
theorem exists_finset_induce_arcCount_ge_of_chromaticNumber {V : Type*} {G : Digraph V}
    (hG : G.IsOriented) {m : ℕ} (hm : 1 ≤ m)
    (hchi : (m : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber) :
    ∃ S : Finset V, S.Nonempty ∧ m ≤ Fintype.card (S : Set V) ∧
      (m - 1) * Fintype.card (S : Set V) ≤ 2 * (G.induce (S : Set V)).arcCount := by
  obtain ⟨S, hSne, hcard, harc⟩ :=
    exists_finset_induce_arcCount_ge_of_not_colorable hG
      (not_colorable_pred_of_le_chromaticNumber hm hchi)
  exact ⟨S, hSne, by omega, harc⟩

/-- Specialization of `exists_finset_induce_arcCount_ge_of_chromaticNumber` to `m`-chromatic
oriented graphs (`IsChromaticOriented G m` with `1 ≤ m`). -/
theorem IsChromaticOriented.exists_finset_induce_arcCount_ge {V : Type*} {G : Digraph V} {m : ℕ}
    (hG : IsChromaticOriented G m) (hm : 1 ≤ m) :
    ∃ S : Finset V, S.Nonempty ∧ m ≤ Fintype.card (S : Set V) ∧
      (m - 1) * Fintype.card (S : Set V) ≤ 2 * (G.induce (S : Set V)).arcCount :=
  exists_finset_induce_arcCount_ge_of_chromaticNumber hG.1 hm hG.2.ge

/-- Strict real arc-density corollary: if `G` is an oriented graph on an arbitrary vertex type `V`
with `(m : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber` (`1 ≤ m`) and `2 * c + 1 < (m : ℝ)`,
then some nonempty finite induced subgraph `G.induce (S : Set V)` has strictly more than
`c * Fintype.card (S : Set V)` arcs. -/
theorem exists_finset_induce_arcCount_gt_of_chromaticNumber {V : Type*} {G : Digraph V}
    (hG : G.IsOriented) {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 2 * c + 1 < (m : ℝ))
    (hchi : (m : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber) :
    ∃ S : Finset V, S.Nonempty ∧ m ≤ Fintype.card (S : Set V) ∧
      c * (Fintype.card (S : Set V) : ℝ) < ((G.induce (S : Set V)).arcCount : ℝ) := by
  obtain ⟨S, hSne, hcard, harc⟩ := exists_finset_induce_arcCount_ge_of_chromaticNumber hG hm hchi
  refine ⟨S, hSne, hcard, ?_⟩
  have hS_pos : (0 : ℝ) < (Fintype.card (S : Set V) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hm hcard
  have harc_real : (((m - 1 : ℕ) : ℝ) * (Fintype.card (S : Set V) : ℝ)) ≤
      2 * ((G.induce (S : Set V)).arcCount : ℝ) := by
    exact_mod_cast harc
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  rw [hm_sub] at harc_real
  have hmul : (2 * c) * (Fintype.card (S : Set V) : ℝ) <
      ((m : ℝ) - 1) * (Fintype.card (S : Set V) : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith) hS_pos
  linarith

end OrientedChromaticReduction

/-! ### Section 4: Finite and Infinite Non-Vacuity Witnesses -/

section Witnesses

/-- For every `m : ℕ`, the transitive tournament on `Fin m` is an `m`-chromatic oriented graph. -/
theorem isChromaticOriented_ofLinearOrder_fin (m : ℕ) :
    IsChromaticOriented (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin m))) m := by
  refine ⟨(Digraph.isTournament_ofLinearOrder _).isOriented, ?_⟩
  have htop : (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin m))).toSimpleGraphInclusive =
      (⊤ : SimpleGraph (Fin m)) :=
    (Digraph.isTournament_ofLinearOrder _).toSimpleGraphInclusive_eq
  rw [htop, SimpleGraph.chromaticNumber_top, Fintype.card_fin]

/-- Infinite-carrier non-vacuity witness: for every `m : ℕ`, lifting the transitive tournament on
`Fin m` along `Prod.fst : Fin m × ℕ → Fin m` (by placing the tournament on fiber `0` and isolating
all other fibers) yields an `m`-chromatic oriented graph on the infinite type `Fin m × ℕ`. -/
theorem exists_infinite_isChromaticOriented (m : ℕ) :
    ∃ G : Digraph (Fin m × ℕ), IsChromaticOriented G m := by
  let G : Digraph (Fin m × ℕ) := ⟨fun p q ↦ p.2 = 0 ∧ q.2 = 0 ∧ p.1 < q.1⟩
  refine ⟨G, ?_, ?_⟩
  · intro p q hpq hqp
    exact lt_asymm hpq.2.2 hqp.2.2
  · apply le_antisymm
    · rw [SimpleGraph.chromaticNumber_le_iff_colorable]
      refine ⟨SimpleGraph.Coloring.mk (fun p ↦ p.1) fun {p q} hpq ↦ ?_⟩
      rcases hpq.2 with h1 | h2
      · exact ne_of_lt h1.2.2
      · exact ne_of_gt h2.2.2
    · let emb : (⊤ : SimpleGraph (Fin m)) ↪g G.toSimpleGraphInclusive :=
        { toFun := fun i ↦ (i, 0)
          inj' := fun i j h ↦ congrArg Prod.fst h
          map_rel_iff' := fun {i j} ↦ by
            simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, G,
              SimpleGraph.top_adj]
            exact ⟨fun h ↦ fun heq ↦ h.1 (congrArg (fun x ↦ (x, 0)) heq),
              fun hne ↦ ⟨fun h ↦ hne (congrArg Prod.fst h),
                (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨rfl, rfl, h⟩) (fun h ↦ ⟨rfl, rfl, h⟩)⟩⟩ }
      have hle := SimpleGraph.chromaticNumber_mono_of_hom emb.toHom
      simpa [SimpleGraph.chromaticNumber_top, Fintype.card_fin] using hle

end Witnesses

end Papers.arxiv_2506_11866
