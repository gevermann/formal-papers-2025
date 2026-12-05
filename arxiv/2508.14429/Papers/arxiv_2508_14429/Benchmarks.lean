module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqiao Ouyang, "Morse-based Modular
   Homology for Evolving Simplicial Complexes", arXiv:2508.14429,
   https://arxiv.org/abs/2508.14429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2508_14429.CriticalComplex
public import Papers.arxiv_2508_14429.LocalizedReduction
public import Papers.arxiv_2508_14429.TopologicalGating
public import Papers.arxiv_2508_14429.StellarSubdivision

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Concrete Benchmark Models (P1, P2, P3) and Simplicial Witnesses

This module formalizes the three evolving-complex benchmark topologies from Section 3 of
Anqiao Ouyang, *Morse-based Modular Homology for Evolving Simplicial Complexes*
(`arXiv:2508.14429`, `main.tex:718-1180`), together with concrete simplicial witnesses exercising
the general discrete Morse, localized reduction, topological gating, and stellar subdivision
theorems:

1. **P1 (`main.tex:718-869`)**: Regular octahedron `octahedron` (`|V|=6, |E|=12, |F|=8, |E_∂|=0`)
   and its opened two-triangle window state `openedOctahedron` (`|V|=6, |E|=11, |F|=6, |E_∂|=4`),
   with explicit `p1Toggle`, gating proofs, and explicit perfect acyclic discrete Morse matchings
   establishing `(β_0, β_1, β_2) = (1, 0, 1)` vs. `(1, 0, 0)` over every field `F`.
2. **P2 (`main.tex:872-986`)**: Standard 3-simplex `standardTetrahedron` (`Δ³`) with an explicit
   cone Morse matching establishing `(β_0, β_1, β_2, β_3) = (1, 0, 0, 0)` over every field `F`,
   together with its `1 → 4` stellar subdivision `subdividedTetrahedron` (`|V|=5, |E|=10, |F|=10,
   |T|=4`, exact deltas `+1, +4, +6, +3`, `Δχ = 0`), exact inverse coarsening, and invariant Betti
   profile.
3. **P3 (`main.tex:988-1180`)**: The abstract `DualForestSystem` cavity/duct model with single-port
   `openPort` / `sealPort` transitions preserving acyclicity, plus a concrete triangulated
   triangular prism shell in `b = 0, 1, 2` open-port states witnessing exact Betti profiles
   `(1, 0, 1)`, `(1, 0, 0)`, and `(1, 1, 0)`.
4. **Triangle simplicial witness (`main.tex:575`)**: The `1`-dimensional triangle complex
   `triangleBoundaryComplex` bridging `boundaryMatrix` directly to `triangleBoundary₁` and
   witnessing the repaired `localizedUpdate` on `triangleBoundary₁Deleted`.

## Main definitions

* `Papers.arxiv_2508_14429.octahedron`, `Papers.arxiv_2508_14429.openedOctahedron`,
  `Papers.arxiv_2508_14429.octahedronMorseMatching`,
  `Papers.arxiv_2508_14429.openedOctahedronMorseMatching`: P1 benchmark complexes and perfect
  discrete Morse matchings.
* `Papers.arxiv_2508_14429.standardTetrahedron`,
  `Papers.arxiv_2508_14429.subdividedTetrahedron`,
  `Papers.arxiv_2508_14429.tetrahedronConeMatching`: P2 benchmark complexes and cone matching.
* `Papers.arxiv_2508_14429.DualForestSystem`, `Papers.arxiv_2508_14429.openPort`,
  `Papers.arxiv_2508_14429.sealPort`, `Papers.arxiv_2508_14429.prismClosed`,
  `Papers.arxiv_2508_14429.prismOnePort`, `Papers.arxiv_2508_14429.prismTwoPorts`: P3 dual
  forest model and concrete `b = 0, 1, 2` shell realizations.
* `Papers.arxiv_2508_14429.triangleBoundaryComplex`: concrete `1`-complex realizing
  `triangleBoundary₁`.

## Main results

* `octahedron_betti`, `openedOctahedron_betti`, `octahedron_gate`, `openedOctahedron_gate`,
  `p1_toggle_betti_transition`: P1 counts, gating, and exact Betti toggle.
* `standardTetrahedron_betti`, `subdividedTetrahedron_counts`, `subdividedTetrahedron_coarsen`,
  `subdividedTetrahedron_betti`: P2 counts, inverse coarsening, and Betti invariance.
* `openPortCount_openPort_of_sealed`, `openPortCount_sealPort_of_open`,
  `exampleDualForest_toggle`, `p3_prism_port_transitions`: P3 dual-forest toggle laws and
  `b = 0, 1, 2` shell profiles.
* `triangleBoundaryComplex_boundaryMatrix`, `triangle_localizedUpdate_repairs_rank`: simplicial
  realization of the Case-1 counterexample and verified dependency-cone repair.
-/

public section

noncomputable section

open TauCeti
open scoped BigOperators

namespace Papers.arxiv_2508_14429

/-! ### Finite Facet-Generated Complex Helpers -/

section FacetHelpers

private def complexOfFacets {n : ℕ} (facets : Finset (Finset (Fin n)))
    (hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f) : AbstractSimplicialComplex (Fin n) where
  faces := {s : Finset (Fin n) | s.Nonempty ∧ ∃ f ∈ facets, s ⊆ f}
  isRelLowerSet_faces := by
    intro s ⟨hsne, f, hf, hsf⟩
    exact ⟨hsne, fun {t} hts htne => ⟨htne, f, hf, hts.trans hsf⟩⟩
  singleton_mem := fun v => by
    obtain ⟨f, hf, hvf⟩ := hcover v
    exact ⟨Finset.singleton_nonempty v, f, hf, Finset.singleton_subset_iff.mpr hvf⟩

private theorem simplexCount_complexOfFacets {n : ℕ} (facets : Finset (Finset (Fin n)))
    (hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f) (k : ℕ) :
    simplexCount (complexOfFacets facets hcover) k =
      (Finset.univ.filter fun s : Finset (Fin n) =>
        s.card = k + 1 ∧ ∃ f ∈ facets, s ⊆ f).card := by
  classical
  let K := complexOfFacets facets hcover
  let : Fintype (AbstractSimplicialComplex.RealizationCell K k) := Fintype.ofFinite _
  rw [simplexCount_eq_card, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun c : AbstractSimplicialComplex.RealizationCell K k =>
    (⟨c.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2, c.1.2.2⟩⟩ :
      {s : Finset (Fin n) // s ∈ Finset.univ.filter fun s : Finset (Fin n) =>
        s.card = k + 1 ∧ ∃ f ∈ facets, s ⊆ f})) ⟨?_, ?_⟩
  · intro c₁ c₂ h
    exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  · rintro ⟨s, hs⟩
    obtain ⟨_, hcard, hex⟩ := Finset.mem_filter.mp hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨⟨⟨s, hne, hex⟩, hcard⟩, rfl⟩

private theorem mem_facets_iff_of_card_three {n : ℕ} {facets : Finset (Finset (Fin n))}
    {hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f}
    (h3 : ∀ f ∈ facets, f.card = 3)
    (t : AbstractSimplicialComplex.RealizationCell (complexOfFacets facets hcover) 2) :
    t.1.1 ∈ facets := by
  obtain ⟨_, f, hf, htf⟩ := t.1.2
  have hle : f.card ≤ t.1.1.card := by rw [h3 f hf, t.2]
  have heq : t.1.1 = f := Finset.eq_of_subset_of_card_le htf hle
  rwa [heq]

private theorem no_three_simplices_of_card_three {n : ℕ} {facets : Finset (Finset (Fin n))}
    {hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f}
    (h3 : ∀ f ∈ facets, f.card = 3) :
    simplexCount (complexOfFacets facets hcover) 3 = 0 := by
  rw [simplexCount_complexOfFacets, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ ⟨hcard, f, hf, hsf⟩
  have hle := Finset.card_le_card hsf
  rw [hcard, h3 f hf] at hle
  omega

private theorem edgeFaceDegree_of_card_three {n : ℕ} {facets : Finset (Finset (Fin n))}
    {hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f}
    (h3 : ∀ f ∈ facets, f.card = 3)
    (e : AbstractSimplicialComplex.RealizationCell (complexOfFacets facets hcover) 1) :
    edgeFaceDegree (complexOfFacets facets hcover) e =
      (facets.filter fun f => e.1.1 ⊆ f).card := by
  classical
  let K := complexOfFacets facets hcover
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
  rw [edgeFaceDegree_eq_card]
  refine Finset.card_bij (fun t _ => t.1.1) ?_ ?_ ?_
  · intro t ht
    have hsub : e.1.1 ⊆ t.1.1 := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨mem_facets_iff_of_card_three h3 t, hsub⟩
  · intro t₁ _ t₂ _ heq
    exact Subtype.ext (Subtype.ext heq)
  · intro f hf
    obtain ⟨hfm, hef⟩ := Finset.mem_filter.mp hf
    have hfc : f.card = 3 := h3 f hfm
    have hne : f.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨⟨⟨f, hne, f, hfm, Finset.Subset.refl f⟩, hfc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩, rfl⟩

private theorem boundaryEdges_card_of_card_three {n : ℕ} {facets : Finset (Finset (Fin n))}
    {hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f}
    (h3 : ∀ f ∈ facets, f.card = 3) :
    (boundaryEdges (complexOfFacets facets hcover)).card =
      (Finset.univ.filter fun e : Finset (Fin n) =>
        e.card = 2 ∧ (facets.filter fun f => e ⊆ f).card = 1).card := by
  classical
  let K := complexOfFacets facets hcover
  refine Finset.card_bij (fun e _ => e.1.1) ?_ ?_ ?_
  · intro e he
    rw [mem_boundaryEdges_iff, edgeFaceDegree_of_card_three h3 e] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, he⟩
  · intro e₁ _ e₂ _ heq
    exact Subtype.ext (Subtype.ext heq)
  · intro e he
    obtain ⟨_, hcard, hdeg1⟩ := Finset.mem_filter.mp he
    have hpos : 0 < (facets.filter fun f => e ⊆ f).card := by omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    obtain ⟨hfm, hef⟩ := Finset.mem_filter.mp hf
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    let ec : AbstractSimplicialComplex.RealizationCell K 1 := ⟨⟨e, hne, f, hfm, hef⟩, hcard⟩
    refine ⟨ec, ?_, rfl⟩
    rw [mem_boundaryEdges_iff, edgeFaceDegree_of_card_three h3 ec]
    exact hdeg1

private theorem isManifoldEdgeCondition_of_card_three {n : ℕ} {facets : Finset (Finset (Fin n))}
    {hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f}
    (h3 : ∀ f ∈ facets, f.card = 3)
    (hcheck : ∀ e : Finset (Fin n), e.card = 2 → (∃ f ∈ facets, e ⊆ f) →
      (facets.filter fun f => e ⊆ f).card = 1 ∨ (facets.filter fun f => e ⊆ f).card = 2) :
    IsManifoldEdgeCondition (complexOfFacets facets hcover) := by
  intro e
  rw [edgeFaceDegree_of_card_three h3 e]
  exact hcheck e.1.1 e.2 e.1.2.2

private theorem dualGraph_adj_of_inter_card {n : ℕ} {facets : Finset (Finset (Fin n))}
    {hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f}
    {t₁ t₂ : AbstractSimplicialComplex.RealizationCell (complexOfFacets facets hcover) 2}
    (hinter : (t₁.1.1 ∩ t₂.1.1).card = 2) :
    (dualGraph (complexOfFacets facets hcover)).Adj t₁ t₂ := by
  rw [dualGraph_adj_iff]
  have hne : t₁ ≠ t₂ := by
    intro h
    subst h
    rw [Finset.inter_self, t₁.2] at hinter
    omega
  have he_ne : (t₁.1.1 ∩ t₂.1.1).Nonempty := Finset.card_pos.mp (by omega)
  have he_mem : t₁.1.1 ∩ t₂.1.1 ∈ complexOfFacets facets hcover :=
    ((complexOfFacets facets hcover).isRelLowerSet_faces t₁.1.2).2 Finset.inter_subset_left he_ne
  exact ⟨hne, ⟨⟨t₁.1.1 ∩ t₂.1.1, he_mem⟩, hinter⟩,
    Finset.inter_subset_left, Finset.inter_subset_right⟩

private theorem oneSkeleton_adj_of_facet {n : ℕ} {facets : Finset (Finset (Fin n))}
    {hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f} {u v : Fin n}
    (hne : u ≠ v) (hmem : ∃ f ∈ facets, ({u, v} : Finset (Fin n)) ⊆ f) :
    (oneSkeleton (complexOfFacets facets hcover)).Adj u v := by
  rw [oneSkeleton_adj_iff]
  exact ⟨hne, Finset.insert_nonempty u {v}, hmem⟩

private theorem acyclic_of_decreasing_rank {ι : Type*} {K : AbstractSimplicialComplex ι}
    {R : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (rank : TauCeti.SetLike.Face K → ℕ)
    (hdec : ∀ a b, VStep R a b → rank b < rank a) :
    ∀ α, ¬ Relation.TransGen (VStep R) α α := by
  have hlt : ∀ {a b}, Relation.TransGen (VStep R) a b → rank b < rank a := by
    intro a b h
    induction h with
    | single hab => exact hdec _ _ hab
    | tail _ hbc ih => exact lt_trans (hdec _ _ hbc) ih
  intro α hα
  exact Nat.lt_irrefl (rank α) (hlt hα)

private theorem criticalSimplexCount_eq_filter_card {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (V : DiscreteMorseMatching K)
    (facets : Finset (Finset (Fin n)))
    (hK : ∀ s : Finset (Fin n), s ∈ K ↔ s.Nonempty ∧ ∃ f ∈ facets, s ⊆ f)
    (isCritB : Finset (Fin n) → Bool)
    (hcrit : ∀ s : TauCeti.SetLike.Face K, IsCritical V s ↔ isCritB s.1 = true)
    (k : ℕ) :
    criticalSimplexCount K V k =
      (Finset.univ.filter fun s : Finset (Fin n) =>
        s.card = k + 1 ∧ (∃ f ∈ facets, s ⊆ f) ∧ isCritB s = true).card := by
  classical
  let : Fintype (CriticalCell K V k) := Fintype.ofFinite _
  rw [criticalSimplexCount_eq_card, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun c : CriticalCell K V k =>
    (⟨c.1.1.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, c.1.2, ((hK c.1.1.1).mp c.1.1.2).2, (hcrit c.1.1).mp c.2⟩⟩ :
      {s : Finset (Fin n) // s ∈ Finset.univ.filter fun s : Finset (Fin n) =>
        s.card = k + 1 ∧ (∃ f ∈ facets, s ⊆ f) ∧ isCritB s = true})) ⟨?_, ?_⟩
  · intro c₁ c₂ h
    exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
  · rintro ⟨s, hs⟩
    obtain ⟨_, hcard, hex, hcb⟩ := Finset.mem_filter.mp hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let f : TauCeti.SetLike.Face K := ⟨s, (hK s).mpr ⟨hne, hex⟩⟩
    exact ⟨⟨⟨f, hcard⟩, (hcrit f).mpr hcb⟩, rfl⟩

private def mkCell2 {n : ℕ} {facets : Finset (Finset (Fin n))}
    {hcover : ∀ v : Fin n, ∃ f ∈ facets, v ∈ f}
    (s : Finset (Fin n)) (hs : s ∈ facets) (hc : s.card = 3) :
    AbstractSimplicialComplex.RealizationCell (complexOfFacets facets hcover) 2 :=
  ⟨⟨s, Finset.card_pos.mp (by omega), s, hs, Finset.Subset.refl s⟩, hc⟩

end FacetHelpers

/-! ### P1: Minimal Topological Perturbation on a Genus-0 Octahedron (`main.tex:718-869`) -/

section BenchmarkP1

/-- The eight triangular facets of the regular octahedron on `Fin 6`
(`0..3 = v₁..v₄`, `4 = t`, `5 = b`), matching Fig. 1 (`main.tex:739-757`). -/
def octahedronFacets : Finset (Finset (Fin 6)) :=
  {{4, 0, 1}, {4, 1, 2}, {4, 2, 3}, {4, 3, 0},
   {5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 0}}

/-- The two-triangle window patch `P = {{t, v₁, v₂}, {t, v₂, v₃}}` sharing interior edge
`e = {t, v₂} = {4, 1}` (`main.tex:724`, `main.tex:749-750`). -/
def octahedronPatch : Finset (Finset (Fin 6)) :=
  {{4, 0, 1}, {4, 1, 2}}

/-- The six remaining triangular facets after `Open(P)` removes `P` and its shared interior edge
`{4, 1}` (`main.tex:728`, `main.tex:774-779`). -/
def openedOctahedronFacets : Finset (Finset (Fin 6)) :=
  octahedronFacets \ octahedronPatch

private theorem octahedronFacets_cover : ∀ v : Fin 6, ∃ f ∈ octahedronFacets, v ∈ f := by
  decide

private theorem openedOctahedronFacets_cover :
    ∀ v : Fin 6, ∃ f ∈ openedOctahedronFacets, v ∈ f := by
  decide

private theorem octahedronFacets_card_three :
    ∀ f ∈ octahedronFacets, f.card = 3 := by
  decide

private theorem openedOctahedronFacets_card_three :
    ∀ f ∈ openedOctahedronFacets, f.card = 3 := by
  decide

/-- The closed regular octahedron `K₀ ≅ S²` (`main.tex:720-723`). -/
def octahedron : AbstractSimplicialComplex (Fin 6) :=
  complexOfFacets octahedronFacets octahedronFacets_cover

/-- The opened octahedron `K₀ \ (P ∪ {e})` with one boundary component of length `4`
(`main.tex:728`, `main.tex:795`). -/
def openedOctahedron : AbstractSimplicialComplex (Fin 6) :=
  complexOfFacets openedOctahedronFacets openedOctahedronFacets_cover

/-- Exact combinatorial identity `openedOctahedron = octahedron \ (P ∪ {{4, 1}})`
(`main.tex:728-730`). -/
theorem openedOctahedron_faces_eq :
    openedOctahedron.faces =
      octahedron.faces \ ({({4, 0, 1} : Finset (Fin 6)), {4, 1, 2}, {4, 1}} : Set _) := by
  ext s
  change (s.Nonempty ∧ ∃ f ∈ openedOctahedronFacets, s ⊆ f) ↔
    (s.Nonempty ∧ ∃ f ∈ octahedronFacets, s ⊆ f) ∧
      s ∉ ({({4, 0, 1} : Finset (Fin 6)), {4, 1, 2}, {4, 1}} : Set _)
  revert s
  decide

/-- `Open(P)` toggle on the two-state P1 octahedron (`main.tex:728-730`). -/
def p1Toggle (isClosed : Bool) : AbstractSimplicialComplex (Fin 6) :=
  if isClosed then octahedron else openedOctahedron

/-- Exact simplex counts and Euler characteristic of the closed octahedron:
`|V| = 6, |E| = 12, |F| = 8, n₃ = 0, |E_∂| = 0, χ = 2` (`main.tex:722`, `main.tex:763`). -/
theorem octahedron_counts :
    simplexCount octahedron 0 = 6 ∧
    simplexCount octahedron 1 = 12 ∧
    simplexCount octahedron 2 = 8 ∧
    simplexCount octahedron 3 = 0 ∧
    (boundaryEdges octahedron).card = 0 ∧
    eulerCharacteristic octahedron 2 = 2 := by
  have h0 : simplexCount octahedron 0 = 6 := by
    rw [octahedron, simplexCount_complexOfFacets]; decide
  have h1 : simplexCount octahedron 1 = 12 := by
    rw [octahedron, simplexCount_complexOfFacets]; decide
  have h2 : simplexCount octahedron 2 = 8 := by
    rw [octahedron, simplexCount_complexOfFacets]; decide
  have h3 : simplexCount octahedron 3 = 0 :=
    no_three_simplices_of_card_three octahedronFacets_card_three
  have hb : (boundaryEdges octahedron).card = 0 := by
    rw [octahedron, boundaryEdges_card_of_card_three octahedronFacets_card_three]; decide
  have hchi : eulerCharacteristic octahedron 2 = 2 := by
    rw [eulerCharacteristic_succ, eulerCharacteristic_succ, eulerCharacteristic_zero, h0, h1, h2]
    norm_num
  exact ⟨h0, h1, h2, h3, hb, hchi⟩

/-- Exact simplex counts and Euler characteristic of the opened octahedron:
`|V| = 6, |E| = 11, |F| = 6, n₃ = 0, |E_∂| = 4, χ = 1` (`main.tex:795`, `main.tex:805-808`). -/
theorem openedOctahedron_counts :
    simplexCount openedOctahedron 0 = 6 ∧
    simplexCount openedOctahedron 1 = 11 ∧
    simplexCount openedOctahedron 2 = 6 ∧
    simplexCount openedOctahedron 3 = 0 ∧
    (boundaryEdges openedOctahedron).card = 4 ∧
    eulerCharacteristic openedOctahedron 2 = 1 := by
  have h0 : simplexCount openedOctahedron 0 = 6 := by
    rw [openedOctahedron, simplexCount_complexOfFacets]; decide
  have h1 : simplexCount openedOctahedron 1 = 11 := by
    rw [openedOctahedron, simplexCount_complexOfFacets]; decide
  have h2 : simplexCount openedOctahedron 2 = 6 := by
    rw [openedOctahedron, simplexCount_complexOfFacets]; decide
  have h3 : simplexCount openedOctahedron 3 = 0 :=
    no_three_simplices_of_card_three openedOctahedronFacets_card_three
  have hb : (boundaryEdges openedOctahedron).card = 4 := by
    rw [openedOctahedron, boundaryEdges_card_of_card_three openedOctahedronFacets_card_three]
    decide
  have hchi : eulerCharacteristic openedOctahedron 2 = 1 := by
    rw [eulerCharacteristic_succ, eulerCharacteristic_succ, eulerCharacteristic_zero, h0, h1, h2]
    norm_num
  exact ⟨h0, h1, h2, h3, hb, hchi⟩

/-- The `1`-skeleton of the closed octahedron is connected. -/
theorem octahedron_oneSkeleton_connected : (oneSkeleton octahedron).Connected := by
  refine ⟨fun u v => ?_⟩
  have hreach : ∀ w : Fin 6, (oneSkeleton octahedron).Reachable 5 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (by decide) (by decide))
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (by decide) (by decide))
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (by decide) (by decide))
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (by decide) (by decide))
    · exact (SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (u := 5) (v := 0)
        (by decide) (by decide))).trans
        (SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (u := 0) (v := 4)
          (by decide) (by decide)))
    · exact SimpleGraph.Reachable.refl 5
  exact (hreach u).symm.trans (hreach v)

/-- The `1`-skeleton of the opened octahedron is connected. -/
theorem openedOctahedron_oneSkeleton_connected : (oneSkeleton openedOctahedron).Connected := by
  refine ⟨fun u v => ?_⟩
  have hreach : ∀ w : Fin 6, (oneSkeleton openedOctahedron).Reachable 5 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (by decide) (by decide))
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (by decide) (by decide))
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (by decide) (by decide))
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (by decide) (by decide))
    · exact (SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (u := 5) (v := 0)
        (by decide) (by decide))).trans
        (SimpleGraph.Adj.reachable (oneSkeleton_adj_of_facet (u := 0) (v := 4)
          (by decide) (by decide)))
    · exact SimpleGraph.Reachable.refl 5
  exact (hreach u).symm.trans (hreach v)

/-- The closed octahedron satisfies the `β_2` triangulated `2`-manifold gate (`main.tex:763`). -/
theorem octahedron_gate : IsTriangulated2ManifoldGate octahedron := by
  refine ⟨octahedron_counts.2.2.2.1, ?_, ?_⟩
  · let t0 : AbstractSimplicialComplex.RealizationCell octahedron 2 :=
      mkCell2 {5, 0, 1} (by decide) (by decide)
    let t1 : AbstractSimplicialComplex.RealizationCell octahedron 2 :=
      mkCell2 {5, 1, 2} (by decide) (by decide)
    let t2 : AbstractSimplicialComplex.RealizationCell octahedron 2 :=
      mkCell2 {5, 2, 3} (by decide) (by decide)
    let t3 : AbstractSimplicialComplex.RealizationCell octahedron 2 :=
      mkCell2 {5, 3, 0} (by decide) (by decide)
    let t4 : AbstractSimplicialComplex.RealizationCell octahedron 2 :=
      mkCell2 {4, 0, 1} (by decide) (by decide)
    let t5 : AbstractSimplicialComplex.RealizationCell octahedron 2 :=
      mkCell2 {4, 1, 2} (by decide) (by decide)
    let t6 : AbstractSimplicialComplex.RealizationCell octahedron 2 :=
      mkCell2 {4, 2, 3} (by decide) (by decide)
    let t7 : AbstractSimplicialComplex.RealizationCell octahedron 2 :=
      mkCell2 {4, 3, 0} (by decide) (by decide)
    have h01 : (dualGraph octahedron).Adj t0 t1 := dualGraph_adj_of_inter_card (by decide)
    have h12 : (dualGraph octahedron).Adj t1 t2 := dualGraph_adj_of_inter_card (by decide)
    have h03 : (dualGraph octahedron).Adj t0 t3 := dualGraph_adj_of_inter_card (by decide)
    have h04 : (dualGraph octahedron).Adj t0 t4 := dualGraph_adj_of_inter_card (by decide)
    have h15 : (dualGraph octahedron).Adj t1 t5 := dualGraph_adj_of_inter_card (by decide)
    have h26 : (dualGraph octahedron).Adj t2 t6 := dualGraph_adj_of_inter_card (by decide)
    have h37 : (dualGraph octahedron).Adj t3 t7 := dualGraph_adj_of_inter_card (by decide)
    have hreach : ∀ t : AbstractSimplicialComplex.RealizationCell octahedron 2,
        (dualGraph octahedron).Reachable t0 t := by
      intro t
      have ht := mem_facets_iff_of_card_three octahedronFacets_card_three t
      have hcast : ∀ s : AbstractSimplicialComplex.RealizationCell octahedron 2,
          t.1.1 = s.1.1 → t = s := fun s hs => Subtype.ext (Subtype.ext hs)
      simp only [octahedronFacets, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h | h | h | h | h | h
      · rw [hcast t4 h]; exact h04.reachable
      · rw [hcast t5 h]; exact h01.reachable.trans h15.reachable
      · rw [hcast t6 h]; exact (h01.reachable.trans h12.reachable).trans h26.reachable
      · rw [hcast t7 h]; exact h03.reachable.trans h37.reachable
      · rw [hcast t0 h]
      · rw [hcast t1 h]; exact h01.reachable
      · rw [hcast t2 h]; exact h01.reachable.trans h12.reachable
      · rw [hcast t3 h]; exact h03.reachable
    have : Nonempty (AbstractSimplicialComplex.RealizationCell octahedron 2) := ⟨t0⟩
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  · exact isManifoldEdgeCondition_of_card_three octahedronFacets_card_three (by decide)

/-- The opened octahedron satisfies the `β_2` triangulated `2`-manifold gate (`main.tex:804`). -/
theorem openedOctahedron_gate : IsTriangulated2ManifoldGate openedOctahedron := by
  refine ⟨openedOctahedron_counts.2.2.2.1, ?_, ?_⟩
  · let t0 : AbstractSimplicialComplex.RealizationCell openedOctahedron 2 :=
      mkCell2 {5, 0, 1} (by decide) (by decide)
    let t1 : AbstractSimplicialComplex.RealizationCell openedOctahedron 2 :=
      mkCell2 {5, 1, 2} (by decide) (by decide)
    let t2 : AbstractSimplicialComplex.RealizationCell openedOctahedron 2 :=
      mkCell2 {5, 2, 3} (by decide) (by decide)
    let t3 : AbstractSimplicialComplex.RealizationCell openedOctahedron 2 :=
      mkCell2 {5, 3, 0} (by decide) (by decide)
    let t6 : AbstractSimplicialComplex.RealizationCell openedOctahedron 2 :=
      mkCell2 {4, 2, 3} (by decide) (by decide)
    let t7 : AbstractSimplicialComplex.RealizationCell openedOctahedron 2 :=
      mkCell2 {4, 3, 0} (by decide) (by decide)
    have h01 : (dualGraph openedOctahedron).Adj t0 t1 := dualGraph_adj_of_inter_card (by decide)
    have h12 : (dualGraph openedOctahedron).Adj t1 t2 := dualGraph_adj_of_inter_card (by decide)
    have h03 : (dualGraph openedOctahedron).Adj t0 t3 := dualGraph_adj_of_inter_card (by decide)
    have h26 : (dualGraph openedOctahedron).Adj t2 t6 := dualGraph_adj_of_inter_card (by decide)
    have h37 : (dualGraph openedOctahedron).Adj t3 t7 := dualGraph_adj_of_inter_card (by decide)
    have hreach : ∀ t : AbstractSimplicialComplex.RealizationCell openedOctahedron 2,
        (dualGraph openedOctahedron).Reachable t0 t := by
      intro t
      have ht := mem_facets_iff_of_card_three openedOctahedronFacets_card_three t
      have hcast : ∀ s : AbstractSimplicialComplex.RealizationCell openedOctahedron 2,
          t.1.1 = s.1.1 → t = s := fun s hs => Subtype.ext (Subtype.ext hs)
      have ht' : t.1.1 ∈ ({({4, 2, 3} : Finset (Fin 6)), {4, 3, 0},
          {5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 0}} : Finset _) := by
        have heq : openedOctahedronFacets = {{4, 2, 3}, {4, 3, 0},
            {5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 0}} := by decide
        rwa [← heq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with h | h | h | h | h | h
      · rw [hcast t6 h]; exact (h01.reachable.trans h12.reachable).trans h26.reachable
      · rw [hcast t7 h]; exact h03.reachable.trans h37.reachable
      · rw [hcast t0 h]
      · rw [hcast t1 h]; exact h01.reachable
      · rw [hcast t2 h]; exact h01.reachable.trans h12.reachable
      · rw [hcast t3 h]; exact h03.reachable
    have : Nonempty (AbstractSimplicialComplex.RealizationCell openedOctahedron 2) := ⟨t0⟩
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  · exact isManifoldEdgeCondition_of_card_three openedOctahedronFacets_card_three (by decide)

private def openedOctahedronPairs : List (Finset (Fin 6) × Finset (Fin 6)) :=
  [({0}, {0, 5}), ({1}, {1, 5}), ({2}, {2, 5}), ({3}, {3, 5}), ({4}, {0, 4}),
   ({0, 1}, {5, 0, 1}), ({1, 2}, {5, 1, 2}), ({2, 3}, {5, 2, 3}), ({3, 0}, {5, 3, 0}),
   ({4, 3}, {4, 3, 0}), ({4, 2}, {4, 2, 3})]

private def octahedronPairs : List (Finset (Fin 6) × Finset (Fin 6)) :=
  ({4, 1}, {4, 1, 2}) :: openedOctahedronPairs

private def octahedronRank (s : Finset (Fin 6)) : ℕ :=
  if s = {4} then 2
  else if s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} then 1
  else if s = {4, 1} then 4
  else if s = {4, 2} then 3
  else if s = {4, 3} then 2
  else if s = {0, 1} ∨ s = {1, 2} ∨ s = {2, 3} ∨ s = {3, 0} then 1
  else 0

private theorem exists_erase_of_codimOne {n : ℕ} {a b : Finset (Fin n)}
    (hsub : a ⊆ b) (hcard : b.card = a.card + 1) :
    ∃ x ∈ b, a = b.erase x := by
  have hdiff : (b \ a).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  have hxb : x ∈ b := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
  have hxa : x ∉ a := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
  refine ⟨x, hxb, ?_⟩
  ext y
  simp only [Finset.mem_erase]
  constructor
  · intro hy
    exact ⟨fun hyx => hxa (hyx ▸ hy), hsub hy⟩
  · rintro ⟨hyx, hyb⟩
    by_contra hya
    have : y ∈ b \ a := Finset.mem_sdiff.mpr ⟨hyb, hya⟩
    rw [hx, Finset.mem_singleton] at this
    exact hyx this

/-- Perfect acyclic discrete Morse matching on the closed octahedron with critical counts
`(n_0^C, n_1^C, n_2^C) = (1, 0, 1)` (`{5}` and `{4, 0, 1}`). -/
def octahedronMorseMatching : DiscreteMorseMatching octahedron where
  pairs := {p | (p.1.1, p.2.1) ∈ octahedronPairs}
  codim_one := fun {α β} h => by
    have hall : octahedronPairs.all
        (fun p => decide (p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall _ h)
  unique_upper := fun {α β₁ β₂} h1 h2 => by
    have hall : octahedronPairs.all
        (fun p => octahedronPairs.all (fun q => decide (p.1 = q.1 → p.2 = q.2))) = true := by
      decide
    ext1
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall _ h1) _ h2) rfl
  unique_lower := fun {α₁ α₂ β} h1 h2 => by
    have hall : octahedronPairs.all
        (fun p => octahedronPairs.all (fun q => decide (p.2 = q.2 → p.1 = q.1))) = true := by
      decide
    ext1
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall _ h1) _ h2) rfl
  disjoint_lower_upper := fun {α β γ} h1 h2 => by
    have hall : octahedronPairs.all
        (fun p => octahedronPairs.all (fun q => decide (p.2 ≠ q.1))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall _ h1) _ h2) rfl
  acyclic := by
    refine acyclic_of_decreasing_rank (fun s => octahedronRank s.1) fun a b hstep => ?_
    rcases hstep with ⟨β, hmatch, hcod, hne⟩
    obtain ⟨x, hx, hbx⟩ := exists_erase_of_codimOne hcod.1 hcod.2
    have hall : octahedronPairs.all (fun p => decide (∀ y : Fin 6, y ∈ p.2 →
        p.2.erase y ≠ p.1 → octahedronRank (p.2.erase y) < octahedronRank p.1)) = true := by
      decide
    have hlt := of_decide_eq_true (List.all_eq_true.mp hall (a.1, β.1) hmatch) x hx
    rw [hbx]
    exact hlt (fun h => hne (Subtype.ext (hbx.trans h)))

/-- Perfect acyclic discrete Morse matching on the opened octahedron with critical counts
`(n_0^C, n_1^C, n_2^C) = (1, 0, 0)` (unique critical vertex `{5}`). -/
def openedOctahedronMorseMatching : DiscreteMorseMatching openedOctahedron where
  pairs := {p | (p.1.1, p.2.1) ∈ openedOctahedronPairs}
  codim_one := fun {α β} h => by
    have hall : openedOctahedronPairs.all
        (fun p => decide (p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall _ h)
  unique_upper := fun {α β₁ β₂} h1 h2 => by
    have hall : openedOctahedronPairs.all
        (fun p => openedOctahedronPairs.all (fun q => decide (p.1 = q.1 → p.2 = q.2))) = true := by
      decide
    ext1
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall _ h1) _ h2) rfl
  unique_lower := fun {α₁ α₂ β} h1 h2 => by
    have hall : openedOctahedronPairs.all
        (fun p => openedOctahedronPairs.all (fun q => decide (p.2 = q.2 → p.1 = q.1))) = true := by
      decide
    ext1
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall _ h1) _ h2) rfl
  disjoint_lower_upper := fun {α β γ} h1 h2 => by
    have hall : openedOctahedronPairs.all
        (fun p => openedOctahedronPairs.all (fun q => decide (p.2 ≠ q.1))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall _ h1) _ h2) rfl
  acyclic := by
    refine acyclic_of_decreasing_rank (fun s => octahedronRank s.1) fun a b hstep => ?_
    rcases hstep with ⟨β, hmatch, hcod, hne⟩
    obtain ⟨x, hx, hbx⟩ := exists_erase_of_codimOne hcod.1 hcod.2
    have hall : openedOctahedronPairs.all (fun p => decide (∀ y : Fin 6, y ∈ p.2 →
        p.2.erase y ≠ p.1 → octahedronRank (p.2.erase y) < octahedronRank p.1)) = true := by
      decide
    have hlt := of_decide_eq_true (List.all_eq_true.mp hall (a.1, β.1) hmatch) x hx
    rw [hbx]
    exact hlt (fun h => hne (Subtype.ext (hbx.trans h)))

/-- Exact critical cell counts `(1, 0, 1, 0)` of `octahedronMorseMatching`. -/
theorem octahedronMorseMatching_counts :
    criticalSimplexCount octahedron octahedronMorseMatching 0 = 1 ∧
    criticalSimplexCount octahedron octahedronMorseMatching 1 = 0 ∧
    criticalSimplexCount octahedron octahedronMorseMatching 2 = 1 ∧
    criticalSimplexCount octahedron octahedronMorseMatching 3 = 0 := by
  let isCritB : Finset (Fin 6) → Bool := fun s =>
    octahedronPairs.all (fun p => decide (p.1 ≠ s ∧ p.2 ≠ s))
  have hmem1 : octahedronPairs.all
      (fun p => decide (p.1.Nonempty ∧ ∃ f ∈ octahedronFacets, p.1 ⊆ f)) = true := by decide
  have hmem2 : octahedronPairs.all
      (fun p => decide (p.2.Nonempty ∧ ∃ f ∈ octahedronFacets, p.2 ⊆ f)) = true := by decide
  have hcrit : ∀ s : TauCeti.SetLike.Face octahedron,
      IsCritical octahedronMorseMatching s ↔ isCritB s.1 = true := by
    intro s
    simp only [isCritB, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hnl, hnu⟩ ⟨a, b⟩ hp
      have ha_mem : a.Nonempty ∧ ∃ f ∈ octahedronFacets, a ⊆ f :=
        of_decide_eq_true (List.all_eq_true.mp hmem1 (a, b) hp)
      have hb_mem : b.Nonempty ∧ ∃ f ∈ octahedronFacets, b ⊆ f :=
        of_decide_eq_true (List.all_eq_true.mp hmem2 (a, b) hp)
      refine ⟨fun ha => hnl ⟨b, hb_mem⟩ ?_, fun hb => hnu ⟨a, ha_mem⟩ ?_⟩
      · change (s.1, b) ∈ octahedronPairs; rwa [← ha]
      · change (a, s.1) ∈ octahedronPairs; rwa [← hb]
    · intro h
      exact ⟨fun β hβ => (h (s.1, β.1) hβ).1 rfl, fun α hα => (h (α.1, s.1) hα).2 rfl⟩
  have hK : ∀ s : Finset (Fin 6),
      s ∈ octahedron ↔ s.Nonempty ∧ ∃ f ∈ octahedronFacets, s ⊆ f := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [criticalSimplexCount_eq_filter_card octahedron octahedronMorseMatching octahedronFacets
      hK isCritB hcrit 0]
    decide
  · rw [criticalSimplexCount_eq_filter_card octahedron octahedronMorseMatching octahedronFacets
      hK isCritB hcrit 1]
    decide
  · rw [criticalSimplexCount_eq_filter_card octahedron octahedronMorseMatching octahedronFacets
      hK isCritB hcrit 2]
    decide
  · rw [criticalSimplexCount_eq_filter_card octahedron octahedronMorseMatching octahedronFacets
      hK isCritB hcrit 3]
    decide

/-- Exact critical cell counts `(1, 0, 0, 0)` of `openedOctahedronMorseMatching`. -/
theorem openedOctahedronMorseMatching_counts :
    criticalSimplexCount openedOctahedron openedOctahedronMorseMatching 0 = 1 ∧
    criticalSimplexCount openedOctahedron openedOctahedronMorseMatching 1 = 0 ∧
    criticalSimplexCount openedOctahedron openedOctahedronMorseMatching 2 = 0 ∧
    criticalSimplexCount openedOctahedron openedOctahedronMorseMatching 3 = 0 := by
  let isCritB : Finset (Fin 6) → Bool := fun s =>
    openedOctahedronPairs.all (fun p => decide (p.1 ≠ s ∧ p.2 ≠ s))
  have hmem1 : openedOctahedronPairs.all
      (fun p => decide (p.1.Nonempty ∧ ∃ f ∈ openedOctahedronFacets, p.1 ⊆ f)) = true := by decide
  have hmem2 : openedOctahedronPairs.all
      (fun p => decide (p.2.Nonempty ∧ ∃ f ∈ openedOctahedronFacets, p.2 ⊆ f)) = true := by decide
  have hcrit : ∀ s : TauCeti.SetLike.Face openedOctahedron,
      IsCritical openedOctahedronMorseMatching s ↔ isCritB s.1 = true := by
    intro s
    simp only [isCritB, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hnl, hnu⟩ ⟨a, b⟩ hp
      have ha_mem : a.Nonempty ∧ ∃ f ∈ openedOctahedronFacets, a ⊆ f :=
        of_decide_eq_true (List.all_eq_true.mp hmem1 (a, b) hp)
      have hb_mem : b.Nonempty ∧ ∃ f ∈ openedOctahedronFacets, b ⊆ f :=
        of_decide_eq_true (List.all_eq_true.mp hmem2 (a, b) hp)
      refine ⟨fun ha => hnl ⟨b, hb_mem⟩ ?_, fun hb => hnu ⟨a, ha_mem⟩ ?_⟩
      · change (s.1, b) ∈ openedOctahedronPairs; rwa [← ha]
      · change (a, s.1) ∈ openedOctahedronPairs; rwa [← hb]
    · intro h
      exact ⟨fun β hβ => (h (s.1, β.1) hβ).1 rfl, fun α hα => (h (α.1, s.1) hα).2 rfl⟩
  have hK : ∀ s : Finset (Fin 6),
      s ∈ openedOctahedron ↔ s.Nonempty ∧ ∃ f ∈ openedOctahedronFacets, s ⊆ f := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [criticalSimplexCount_eq_filter_card openedOctahedron openedOctahedronMorseMatching
      openedOctahedronFacets hK isCritB hcrit 0]
    decide
  · rw [criticalSimplexCount_eq_filter_card openedOctahedron openedOctahedronMorseMatching
      openedOctahedronFacets hK isCritB hcrit 1]
    decide
  · rw [criticalSimplexCount_eq_filter_card openedOctahedron openedOctahedronMorseMatching
      openedOctahedronFacets hK isCritB hcrit 2]
    decide
  · rw [criticalSimplexCount_eq_filter_card openedOctahedron openedOctahedronMorseMatching
      openedOctahedronFacets hK isCritB hcrit 3]
    decide

/-- **P1 closed octahedron Betti profile over any field `F`** (`main.tex:813-820`):
`(β_0, β_1, β_2) = (1, 0, 1)`. -/
theorem octahedron_betti (F : Type*) [Field F] :
    simplicialBetti octahedron F 0 = 1 ∧
    simplicialBetti octahedron F 1 = 0 ∧
    simplicialBetti octahedron F 2 = 1 := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := octahedronMorseMatching_counts
  refine ⟨?_, ?_, ?_⟩
  · rw [simplicialBetti_eq_criticalSimplexCount_of_neighbors_zero octahedron
      octahedronMorseMatching F 0 (Or.inl rfl) hc1, hc0]
  · have hle := weak_morse_inequality octahedron octahedronMorseMatching F 1
    omega
  · rw [simplicialBetti_eq_criticalSimplexCount_of_neighbors_zero octahedron
      octahedronMorseMatching F 2 (Or.inr hc1) hc3, hc2]

/-- **P1 opened octahedron Betti profile over any field `F`** (`main.tex:813-820`):
`(β_0, β_1, β_2) = (1, 0, 0)`. -/
theorem openedOctahedron_betti (F : Type*) [Field F] :
    simplicialBetti openedOctahedron F 0 = 1 ∧
    simplicialBetti openedOctahedron F 1 = 0 ∧
    simplicialBetti openedOctahedron F 2 = 0 := by
  obtain ⟨hc0, hc1, hc2, _⟩ := openedOctahedronMorseMatching_counts
  refine ⟨?_, ?_, ?_⟩
  · rw [simplicialBetti_eq_criticalSimplexCount_of_neighbors_zero openedOctahedron
      openedOctahedronMorseMatching F 0 (Or.inl rfl) hc1, hc0]
  · have hle := weak_morse_inequality openedOctahedron openedOctahedronMorseMatching F 1
    omega
  · have hle := weak_morse_inequality openedOctahedron openedOctahedronMorseMatching F 2
    omega

/-- **P1 minimal toggle transition** (`main.tex:805-822`): opening the two-triangle window `P`
keeps `|V| = 6`, decrements `|E|` by `1` (`12 → 11`) and `|F|` by `2` (`8 → 6`), preserves
`β_0 = 1` and `β_1 = 0`, and toggles `β_2 : 1 → 0`, matching both discrete Morse homology and
the `ZMod 2` topological gate. -/
theorem p1_toggle_betti_transition :
    simplexCount octahedron 0 = simplexCount openedOctahedron 0 ∧
    simplexCount openedOctahedron 1 + 1 = simplexCount octahedron 1 ∧
    simplexCount openedOctahedron 2 + 2 = simplexCount octahedron 2 ∧
    simplicialBetti openedOctahedron (ZMod 2) 0 = simplicialBetti octahedron (ZMod 2) 0 ∧
    simplicialBetti openedOctahedron (ZMod 2) 1 = simplicialBetti octahedron (ZMod 2) 1 ∧
    simplicialBetti octahedron (ZMod 2) 2 = 1 ∧
    simplicialBetti openedOctahedron (ZMod 2) 2 = 0 := by
  have htr := disk_port_open_betti_transition octahedron openedOctahedron
    octahedron_gate octahedron_oneSkeleton_connected
    openedOctahedron_gate openedOctahedron_oneSkeleton_connected
    0 0 (by simp [octahedron_counts.2.2.2.2.2])
    (by rw [octahedron_counts.2.2.2.2.2, openedOctahedron_counts.2.2.2.2.2]; norm_num)
    (by simp [octahedron_counts.2.2.2.2.1])
    (by rw [openedOctahedron_counts.2.2.2.2.1]; decide)
  obtain ⟨hv0, he0, hf0, _, _, _⟩ := octahedron_counts
  obtain ⟨hv1, he1, hf1, _, _, _⟩ := openedOctahedron_counts
  obtain ⟨hb0, hb10, _⟩ := htr
  obtain ⟨hb1, hb2c, hb2o⟩ := hb10 rfl
  exact ⟨by omega, by omega, by omega, hb0, hb1, hb2c, hb2o⟩

end BenchmarkP1

/-! ### P2: Tetrahedral `1 → 4` Stellar Subdivision and Exact Coarsening (`main.tex:872-986`) -/

section BenchmarkP2

/-- The standard `3`-simplex `Δ³` on `Fin 4`, serving as the minimal tetrahedral `3`-ball for P2
(`main.tex:874`, `main.tex:907-951`). -/
def standardTetrahedron : AbstractSimplicialComplex (Fin 4) := ⊤

/-- The unique top `3`-simplex `{0, 1, 2, 3}` is maximal in `standardTetrahedron`. -/
theorem standardTetrahedron_maximal :
    IsMaximalFace standardTetrahedron (Finset.univ : Finset (Fin 4)) := by
  refine ⟨Finset.univ_nonempty, fun σ _ hsub => ?_⟩
  exact Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x)

/-- The `1 → 4` stellar subdivision of `standardTetrahedron` inserting barycentric vertex
`⊥ : WithBot (Fin 4)` (`main.tex:921-958`). -/
def subdividedTetrahedron : AbstractSimplicialComplex (WithBot (Fin 4)) :=
  stellarSubdivide standardTetrahedron Finset.univ standardTetrahedron_maximal.1 (by decide)

/-- Cone discrete Morse matching on `standardTetrahedron` pairing every face `s` with `0 ∉ s`
against `insert 0 s`, leaving only `{0}` critical. -/
def tetrahedronConeMatching : DiscreteMorseMatching standardTetrahedron where
  pairs := {p | (0 : Fin 4) ∉ p.1.1 ∧ p.2.1 = insert 0 p.1.1}
  codim_one := fun {α β} ⟨h0, heq⟩ => by
    refine ⟨heq ▸ Finset.subset_insert 0 α.1, ?_⟩
    rw [heq, Finset.card_insert_of_notMem h0]
  unique_upper := fun {α β₁ β₂} ⟨_, h1⟩ ⟨_, h2⟩ => by
    ext1; exact h1.trans h2.symm
  unique_lower := fun {α₁ α₂ β} ⟨h01, h1⟩ ⟨h02, h2⟩ => by
    ext1
    have h := congrArg (fun s : Finset (Fin 4) => s.erase 0) (h1.symm.trans h2)
    simpa [Finset.erase_insert h01, Finset.erase_insert h02] using h
  disjoint_lower_upper := fun {α β γ} ⟨_, h1⟩ ⟨h02, _⟩ =>
    h02 (h1 ▸ Finset.mem_insert_self 0 α.1)
  acyclic := by
    refine acyclic_of_decreasing_rank (fun s => if (0 : Fin 4) ∈ s.1 then 0 else 1)
      fun a b hstep => ?_
    rcases hstep with ⟨β, ⟨h0a, hβ⟩, hcod, hne⟩
    dsimp only at h0a hβ
    have h0b : (0 : Fin 4) ∈ b.1 := by
      by_contra h0nb
      have hsub : b.1 ⊆ a.1 := by
        intro x hx
        rcases Finset.mem_insert.mp (hβ ▸ hcod.1 hx) with rfl | hxa
        · exact (h0nb hx).elim
        · exact hxa
      have hcard : a.1.card ≤ b.1.card := by
        have hc := hcod.2
        rw [hβ, Finset.card_insert_of_notMem h0a] at hc
        omega
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard))
    simp [h0a, h0b]

/-- Exact critical cell counts of `tetrahedronConeMatching`: `n_0^C = 1`, `n_{k+1}^C = 0`. -/
theorem tetrahedronConeMatching_counts :
    criticalSimplexCount standardTetrahedron tetrahedronConeMatching 0 = 1 ∧
    ∀ k, criticalSimplexCount standardTetrahedron tetrahedronConeMatching (k + 1) = 0 := by
  have hcrit_iff : ∀ s : TauCeti.SetLike.Face standardTetrahedron,
      IsCritical tetrahedronConeMatching s ↔ s.1 = {0} := by
    intro s
    constructor
    · rintro ⟨hnl, hnu⟩
      have h0 : (0 : Fin 4) ∈ s.1 := by
        by_contra h0n
        exact hnl ⟨insert 0 s.1, Finset.insert_nonempty _ _⟩ ⟨h0n, rfl⟩
      by_contra hne
      have her_ne : (s.1.erase 0).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hx0
          have : x ∈ s.1.erase 0 := Finset.mem_erase.mpr ⟨hx0, hx⟩
          rw [hempty] at this
          exact Finset.notMem_empty x this
        · rintro rfl; exact h0
      exact hnu ⟨s.1.erase 0, her_ne⟩ ⟨Finset.notMem_erase 0 s.1, (Finset.insert_erase h0).symm⟩
    · intro hs
      refine ⟨fun β ⟨h0, _⟩ => h0 (hs ▸ Finset.mem_singleton_self 0), fun α ⟨h0, hβ⟩ => ?_⟩
      have h1 : α.1.card + 1 = 1 := by
        have := congrArg Finset.card (hs.symm.trans hβ)
        simpa [Finset.card_insert_of_notMem h0] using this
      have hpos : 0 < α.1.card := Finset.card_pos.mpr α.2
      omega
  constructor
  · classical
    let : Fintype (CriticalCell standardTetrahedron tetrahedronConeMatching 0) :=
      Fintype.ofFinite _
    rw [criticalSimplexCount_eq_card]
    let c0 : CriticalCell standardTetrahedron tetrahedronConeMatching 0 :=
      ⟨⟨⟨{0}, Finset.singleton_nonempty 0⟩, rfl⟩, (hcrit_iff _).mpr rfl⟩
    refine Fintype.card_eq_one_iff.mpr ⟨c0, fun c => ?_⟩
    exact Subtype.ext (Subtype.ext (Subtype.ext ((hcrit_iff c.1.1).mp c.2)))
  · intro k
    classical
    let : Fintype (CriticalCell standardTetrahedron tetrahedronConeMatching (k + 1)) :=
      Fintype.ofFinite _
    rw [criticalSimplexCount_eq_card, Fintype.card_eq_zero_iff]
    refine ⟨fun c => ?_⟩
    have h0 := (hcrit_iff c.1.1).mp c.2
    have hc := c.1.2
    rw [h0, Finset.card_singleton] at hc
    omega

/-- **P2 initial `3`-ball Betti profile over any field `F`** (`main.tex:876`):
`β_0(Δ³; F) = 1` and `β_{k+1}(Δ³; F) = 0` for all `k`
(in particular `(β_0, β_1, β_2) = (1, 0, 0)`). -/
theorem standardTetrahedron_betti (F : Type*) [Field F] :
    simplicialBetti standardTetrahedron F 0 = 1 ∧
    ∀ k, simplicialBetti standardTetrahedron F (k + 1) = 0 := by
  obtain ⟨hc0, hcs⟩ := tetrahedronConeMatching_counts
  refine ⟨?_, fun k => ?_⟩
  · rw [simplicialBetti_eq_criticalSimplexCount_of_neighbors_zero standardTetrahedron
      tetrahedronConeMatching F 0 (Or.inl rfl) (hcs 0), hc0]
  · have hle := weak_morse_inequality standardTetrahedron tetrahedronConeMatching F (k + 1)
    rw [hcs k] at hle
    omega

/-- Exact simplex counts of `standardTetrahedron` (`(4, 6, 4, 1)`) and `subdividedTetrahedron`
(`(5, 10, 10, 4)`), with `χ = 1` invariant (`main.tex:956-961`). -/
theorem subdividedTetrahedron_counts :
    simplexCount standardTetrahedron 0 = 4 ∧
    simplexCount standardTetrahedron 1 = 6 ∧
    simplexCount standardTetrahedron 2 = 4 ∧
    simplexCount standardTetrahedron 3 = 1 ∧
    simplexCount subdividedTetrahedron 0 = 5 ∧
    simplexCount subdividedTetrahedron 1 = 10 ∧
    simplexCount subdividedTetrahedron 2 = 10 ∧
    simplexCount subdividedTetrahedron 3 = 4 ∧
    eulerCharacteristic standardTetrahedron 3 = 1 ∧
    eulerCharacteristic subdividedTetrahedron 3 = 1 := by
  have htop_eq : standardTetrahedron =
      complexOfFacets {Finset.univ} (fun v => ⟨Finset.univ, Finset.mem_singleton_self _,
        Finset.mem_univ v⟩) := by
    ext s
    change s.Nonempty ↔ s.Nonempty ∧ ∃ f ∈ ({Finset.univ} : Finset _), s ⊆ f
    simp
  have hs0 : simplexCount standardTetrahedron 0 = 4 := by
    rw [htop_eq, simplexCount_complexOfFacets]; decide
  have hs1 : simplexCount standardTetrahedron 1 = 6 := by
    rw [htop_eq, simplexCount_complexOfFacets]; decide
  have hs2 : simplexCount standardTetrahedron 2 = 4 := by
    rw [htop_eq, simplexCount_complexOfFacets]; decide
  have hs3 : simplexCount standardTetrahedron 3 = 1 := by
    rw [htop_eq, simplexCount_complexOfFacets]; decide
  obtain ⟨hd0, hd1, hd2, hd3, _, hchi_eq⟩ :=
    stellarSubdivide_simplexCount_tetrahedron standardTetrahedron_maximal (by decide)
  have hchi0 : eulerCharacteristic standardTetrahedron 3 = 1 := by
    rw [eulerCharacteristic_succ, eulerCharacteristic_succ, eulerCharacteristic_succ,
      eulerCharacteristic_zero, hs0, hs1, hs2, hs3]
    norm_num
  refine ⟨hs0, hs1, hs2, hs3, ?_, ?_, ?_, ?_, hchi0, ?_⟩
  · change simplexCount (stellarSubdivide standardTetrahedron Finset.univ
      standardTetrahedron_maximal.1 (by decide)) 0 = 5
    omega
  · change simplexCount (stellarSubdivide standardTetrahedron Finset.univ
      standardTetrahedron_maximal.1 (by decide)) 1 = 10
    omega
  · change simplexCount (stellarSubdivide standardTetrahedron Finset.univ
      standardTetrahedron_maximal.1 (by decide)) 2 = 10
    omega
  · change simplexCount (stellarSubdivide standardTetrahedron Finset.univ
      standardTetrahedron_maximal.1 (by decide)) 3 = 4
    omega
  · change eulerCharacteristic (stellarSubdivide standardTetrahedron Finset.univ
      standardTetrahedron_maximal.1 (by decide)) 3 = 1
    rw [hchi_eq 3 (le_refl 3), hchi0]

/-- Exact coarsening inverse on `subdividedTetrahedron` recovers `standardTetrahedron`
(`main.tex:957`). -/
theorem subdividedTetrahedron_coarsen :
    coarsenMaximal subdividedTetrahedron Finset.univ (by decide) = standardTetrahedron :=
  coarsenMaximal_stellarSubdivide standardTetrahedron_maximal (by decide)

/-- **P2 Betti-number invariance on the subdivided `3`-ball over any field `F`**
(`main.tex:961`): `β_0 = 1` and `β_{k+1} = 0` for all `k`. -/
theorem subdividedTetrahedron_betti (F : Type*) [Field F] :
    simplicialBetti subdividedTetrahedron F 0 = 1 ∧
    ∀ k, simplicialBetti subdividedTetrahedron F (k + 1) = 0 := by
  have hb := standardTetrahedron_betti F
  refine ⟨?_, fun k => ?_⟩
  · rw [subdividedTetrahedron, stellarSubdivide_betti_eq standardTetrahedron_maximal (by decide),
      hb.1]
  · rw [subdividedTetrahedron, stellarSubdivide_betti_eq standardTetrahedron_maximal (by decide),
      hb.2 k]

end BenchmarkP2

/-! ### P3: Dual-Forest Cavity/Duct Maintenance and Triangulated Shell (`main.tex:988-1180`) -/

section BenchmarkP3

/-- Abstract dual-forest cavity/duct system (`main.tex:989`, `main.tex:1056-1058`):
conceptual cavities `C` linked by an acyclic duct graph `ductGraph`, together with boundary ports
`P` mapped to cavities and their current open/sealed states. -/
@[ext]
structure DualForestSystem (C P : Type*) [Fintype C] [Fintype P] where
  /-- Conceptual duct adjacency graph on cavities. -/
  ductGraph : SimpleGraph C
  /-- Forest (acyclicity) constraint ensuring local port edits do not create global handles. -/
  acyclic : ductGraph.IsAcyclic
  /-- Cavity associated to each boundary port. -/
  portCavity : P → C
  /-- Open/sealed status of each port (`true` = open, `false` = sealed). -/
  isOpen : P → Bool

/-- Number `b` of currently open ports in a `DualForestSystem` (`main.tex:1057`). -/
def openPortCount {C P : Type*} [Fintype C] [Fintype P] (S : DualForestSystem C P) : ℕ :=
  (Finset.univ.filter fun p => S.isOpen p = true).card

/-- Atomic port-opening edit on a `DualForestSystem`: opens port `p` while preserving the acyclic
duct forest (`main.tex:1136-1138`). -/
def openPort {C P : Type*} [Fintype C] [Fintype P] [DecidableEq P]
    (S : DualForestSystem C P) (p : P) : DualForestSystem C P where
  ductGraph := S.ductGraph
  acyclic := S.acyclic
  portCavity := S.portCavity
  isOpen q := if q = p then true else S.isOpen q

/-- Atomic port-sealing edit on a `DualForestSystem`: seals port `p` while preserving the acyclic
duct forest (`main.tex:1136-1138`). -/
def sealPort {C P : Type*} [Fintype C] [Fintype P] [DecidableEq P]
    (S : DualForestSystem C P) (p : P) : DualForestSystem C P where
  ductGraph := S.ductGraph
  acyclic := S.acyclic
  portCavity := S.portCavity
  isOpen q := if q = p then false else S.isOpen q

/-- Opening a sealed port increments `openPortCount` by `1` (`main.tex:1138`). -/
theorem openPortCount_openPort_of_sealed {C P : Type*} [Fintype C] [Fintype P] [DecidableEq P]
    (S : DualForestSystem C P) {p : P} (hsealed : S.isOpen p = false) :
    openPortCount (openPort S p) = openPortCount S + 1 := by
  unfold openPortCount
  have hset : (Finset.univ.filter fun q => (openPort S p).isOpen q = true) =
      insert p (Finset.univ.filter fun q => S.isOpen q = true) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, openPort]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp]
  have hnotmem : p ∉ Finset.univ.filter (fun q => S.isOpen q = true) := by
    simp [hsealed]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Sealing an open port decrements `openPortCount` by `1` (`main.tex:1138`). -/
theorem openPortCount_sealPort_of_open {C P : Type*} [Fintype C] [Fintype P] [DecidableEq P]
    (S : DualForestSystem C P) {p : P} (hopen : S.isOpen p = true) :
    openPortCount (sealPort S p) + 1 = openPortCount S := by
  unfold openPortCount
  have hset : (Finset.univ.filter fun q => (sealPort S p).isOpen q = true) =
      (Finset.univ.filter fun q => S.isOpen q = true).erase p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, sealPort]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp]
  have hmem : p ∈ Finset.univ.filter (fun q => S.isOpen q = true) := by
    simp [hopen]
  rw [hset, Finset.card_erase_add_one hmem]

/-- `sealPort` and `openPort` are exact local inverses when toggling a sealed port. -/
theorem sealPort_openPort_of_sealed {C P : Type*} [Fintype C] [Fintype P] [DecidableEq P]
    (S : DualForestSystem C P) {p : P} (hsealed : S.isOpen p = false) :
    sealPort (openPort S p) p = S := by
  ext q
  · rfl
  · rfl
  · simp only [sealPort, openPort]
    by_cases hqp : q = p
    · subst hqp; simp [hsealed]
    · simp [hqp]

/-- Representative 3-cavity, 2-port dual-forest configuration from Fig. 7 (`main.tex:1009-1050`):
path `C₁ — C₂ — C₃` with port `0` (at `C₁`) open and port `1` (at `C₃`) sealed. -/
def exampleDualForest : DualForestSystem (Fin 3) (Fin 2) where
  ductGraph :=
    { Adj := fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨fun _ _ h => by tauto⟩
      loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩ }
  acyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnodup := hc.support_nodup
    have hsub : c.support.tail.length ≤ 3 := by
      have hcard : c.support.tail.toFinset.card ≤ Fintype.card (Fin 3) :=
        Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hnodup, Fintype.card_fin] at hcard
      exact hcard
    have hlen_eq : c.length = 3 := by
      have hsup := c.length_support
      have htl : c.support.tail.length = c.length := by
        cases hs : c.support with
        | nil => simp [SimpleGraph.Walk.support_ne_nil] at hs
        | cons x xs =>
          simp only [List.tail_cons]
          rw [hs, List.length_cons] at hsup
          omega
      omega
    have htri : ∀ a b d : Fin 3,
        ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) →
        ((b = 0 ∧ d = 1) ∨ (b = 1 ∧ d = 0) ∨ (b = 1 ∧ d = 2) ∨ (b = 2 ∧ d = 1)) →
        ((d = 0 ∧ a = 1) ∨ (d = 1 ∧ a = 0) ∨ (d = 1 ∧ a = 2) ∨ (d = 2 ∧ a = 1)) → False := by
      decide
    match c, hlen_eq with
    | .cons h1 (.cons h2 (.cons h3 .nil)), _ => exact htri _ _ _ h1 h2 h3
  portCavity p := if p = 0 then 0 else 2
  isOpen p := p == 0

/-- `exampleDualForest` starts with `1` open port (`0`), and opening port `1` increases `b`
to `2`. -/
theorem exampleDualForest_toggle :
    openPortCount exampleDualForest = 1 ∧
    openPortCount (openPort exampleDualForest 1) = 2 ∧
    openPortCount (sealPort exampleDualForest 0) = 0 := by
  have h1 : openPortCount exampleDualForest = 1 := by
    unfold openPortCount exampleDualForest; decide
  refine ⟨h1, ?_, ?_⟩
  · rw [openPortCount_openPort_of_sealed exampleDualForest (by decide), h1]
  · have h := openPortCount_sealPort_of_open exampleDualForest (p := 0) (by decide)
    omega

/-- The `6` lateral triangular facets of a triangulated triangular prism on `Fin 6`
(top ring `0-1-2`, bottom ring `3-4-5`), realizing a genus-`0` shell with `2` open ports. -/
def prismLateralFacets : Finset (Finset (Fin 6)) :=
  {{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {2, 0, 5}, {0, 5, 3}}

/-- Facets of the triangular prism shell with `1` open port (bottom cap `{3, 4, 5}` sealed). -/
def prismOnePortFacets : Finset (Finset (Fin 6)) :=
  insert {3, 4, 5} prismLateralFacets

/-- Facets of the fully sealed triangular prism shell (`b = 0`, both caps `{0,1,2}` and `{3,4,5}`
present). -/
def prismClosedFacets : Finset (Finset (Fin 6)) :=
  insert {0, 1, 2} prismOnePortFacets

private theorem prismLateralFacets_cover : ∀ v : Fin 6, ∃ f ∈ prismLateralFacets, v ∈ f := by
  decide

private theorem prismOnePortFacets_cover : ∀ v : Fin 6, ∃ f ∈ prismOnePortFacets, v ∈ f := by
  decide

private theorem prismClosedFacets_cover : ∀ v : Fin 6, ∃ f ∈ prismClosedFacets, v ∈ f := by
  decide

private theorem prismLateralFacets_card_three : ∀ f ∈ prismLateralFacets, f.card = 3 := by
  decide

private theorem prismOnePortFacets_card_three : ∀ f ∈ prismOnePortFacets, f.card = 3 := by
  decide

private theorem prismClosedFacets_card_three : ∀ f ∈ prismClosedFacets, f.card = 3 := by
  decide

/-- Concrete P3 genus-`0` triangulated shell with `b = 0` open ports (sealed triangular prism). -/
def prismClosed : AbstractSimplicialComplex (Fin 6) :=
  complexOfFacets prismClosedFacets prismClosedFacets_cover

/-- Concrete P3 genus-`0` triangulated shell with `b = 1` open port (top cap removed). -/
def prismOnePort : AbstractSimplicialComplex (Fin 6) :=
  complexOfFacets prismOnePortFacets prismOnePortFacets_cover

/-- Concrete P3 genus-`0` triangulated shell with `b = 2` open ports (both caps removed,
topological cylinder). -/
def prismTwoPorts : AbstractSimplicialComplex (Fin 6) :=
  complexOfFacets prismLateralFacets prismLateralFacets_cover

/-- Exact simplex counts, boundary-edge counts, and Euler characteristics across the `b = 0, 1, 2`
P3 shell states. -/
theorem prism_counts :
    (simplexCount prismClosed 0 = 6 ∧ simplexCount prismClosed 1 = 12 ∧
      simplexCount prismClosed 2 = 8 ∧ (boundaryEdges prismClosed).card = 0 ∧
      eulerCharacteristic prismClosed 2 = 2) ∧
    (simplexCount prismOnePort 0 = 6 ∧ simplexCount prismOnePort 1 = 12 ∧
      simplexCount prismOnePort 2 = 7 ∧ (boundaryEdges prismOnePort).card = 3 ∧
      eulerCharacteristic prismOnePort 2 = 1) ∧
    (simplexCount prismTwoPorts 0 = 6 ∧ simplexCount prismTwoPorts 1 = 12 ∧
      simplexCount prismTwoPorts 2 = 6 ∧ (boundaryEdges prismTwoPorts).card = 6 ∧
      eulerCharacteristic prismTwoPorts 2 = 0) := by
  have hc0 : simplexCount prismClosed 0 = 6 := by
    rw [prismClosed, simplexCount_complexOfFacets]; decide
  have hc1 : simplexCount prismClosed 1 = 12 := by
    rw [prismClosed, simplexCount_complexOfFacets]; decide
  have hc2 : simplexCount prismClosed 2 = 8 := by
    rw [prismClosed, simplexCount_complexOfFacets]; decide
  have hcb : (boundaryEdges prismClosed).card = 0 := by
    rw [prismClosed, boundaryEdges_card_of_card_three prismClosedFacets_card_three]; decide
  have hcchi : eulerCharacteristic prismClosed 2 = 2 := by
    rw [eulerCharacteristic_succ, eulerCharacteristic_succ, eulerCharacteristic_zero, hc0, hc1, hc2]
    norm_num
  have ho0 : simplexCount prismOnePort 0 = 6 := by
    rw [prismOnePort, simplexCount_complexOfFacets]; decide
  have ho1 : simplexCount prismOnePort 1 = 12 := by
    rw [prismOnePort, simplexCount_complexOfFacets]; decide
  have ho2 : simplexCount prismOnePort 2 = 7 := by
    rw [prismOnePort, simplexCount_complexOfFacets]; decide
  have hob : (boundaryEdges prismOnePort).card = 3 := by
    rw [prismOnePort, boundaryEdges_card_of_card_three prismOnePortFacets_card_three]; decide
  have hochi : eulerCharacteristic prismOnePort 2 = 1 := by
    rw [eulerCharacteristic_succ, eulerCharacteristic_succ, eulerCharacteristic_zero, ho0, ho1, ho2]
    norm_num
  have ht0 : simplexCount prismTwoPorts 0 = 6 := by
    rw [prismTwoPorts, simplexCount_complexOfFacets]; decide
  have ht1 : simplexCount prismTwoPorts 1 = 12 := by
    rw [prismTwoPorts, simplexCount_complexOfFacets]; decide
  have ht2 : simplexCount prismTwoPorts 2 = 6 := by
    rw [prismTwoPorts, simplexCount_complexOfFacets]; decide
  have htb : (boundaryEdges prismTwoPorts).card = 6 := by
    rw [prismTwoPorts, boundaryEdges_card_of_card_three prismLateralFacets_card_three]; decide
  have htchi : eulerCharacteristic prismTwoPorts 2 = 0 := by
    rw [eulerCharacteristic_succ, eulerCharacteristic_succ, eulerCharacteristic_zero, ht0, ht1, ht2]
    norm_num
  exact ⟨⟨hc0, hc1, hc2, hcb, hcchi⟩, ⟨ho0, ho1, ho2, hob, hochi⟩, ⟨ht0, ht1, ht2, htb, htchi⟩⟩

private theorem prism_oneSkeleton_connected_of_lateral {facets : Finset (Finset (Fin 6))}
    {hcover : ∀ v : Fin 6, ∃ f ∈ facets, v ∈ f}
    (hsub : prismLateralFacets ⊆ facets) :
    (oneSkeleton (complexOfFacets facets hcover)).Connected := by
  have hadj : ∀ u v : Fin 6, u ≠ v → (∃ f ∈ prismLateralFacets, ({u, v} : Finset (Fin 6)) ⊆ f) →
      (oneSkeleton (complexOfFacets facets hcover)).Adj u v := fun u v hne ⟨f, hf, hfv⟩ =>
    oneSkeleton_adj_of_facet hne ⟨f, hsub hf, hfv⟩
  have hreach : ∀ w : Fin 6, (oneSkeleton (complexOfFacets facets hcover)).Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact (hadj 0 1 (by decide) (by decide)).reachable
    · exact (hadj 0 2 (by decide) (by decide)).reachable
    · exact (hadj 0 3 (by decide) (by decide)).reachable
    · exact (hadj 0 1 (by decide) (by decide)).reachable.trans
        (hadj 1 4 (by decide) (by decide)).reachable
    · exact (hadj 0 5 (by decide) (by decide)).reachable
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩

/-- All three P3 prism shell states (`b = 0, 1, 2`) satisfy `IsTriangulated2ManifoldGate` and
have connected `1`-skeletons. -/
theorem prism_gates_and_connected :
    IsTriangulated2ManifoldGate prismClosed ∧ (oneSkeleton prismClosed).Connected ∧
    IsTriangulated2ManifoldGate prismOnePort ∧ (oneSkeleton prismOnePort).Connected ∧
    IsTriangulated2ManifoldGate prismTwoPorts ∧ (oneSkeleton prismTwoPorts).Connected := by
  have hconnC : (oneSkeleton prismClosed).Connected :=
    prism_oneSkeleton_connected_of_lateral (by decide)
  have hconnO : (oneSkeleton prismOnePort).Connected :=
    prism_oneSkeleton_connected_of_lateral (by decide)
  have hconnT : (oneSkeleton prismTwoPorts).Connected :=
    prism_oneSkeleton_connected_of_lateral (Finset.Subset.refl _)
  have hgateT : IsTriangulated2ManifoldGate prismTwoPorts := by
    refine ⟨no_three_simplices_of_card_three prismLateralFacets_card_three, ?_,
      isManifoldEdgeCondition_of_card_three prismLateralFacets_card_three (by decide)⟩
    let l0 : AbstractSimplicialComplex.RealizationCell prismTwoPorts 2 :=
      mkCell2 {0, 1, 3} (by decide) (by decide)
    let l1 : AbstractSimplicialComplex.RealizationCell prismTwoPorts 2 :=
      mkCell2 {1, 3, 4} (by decide) (by decide)
    let l2 : AbstractSimplicialComplex.RealizationCell prismTwoPorts 2 :=
      mkCell2 {1, 2, 4} (by decide) (by decide)
    let l3 : AbstractSimplicialComplex.RealizationCell prismTwoPorts 2 :=
      mkCell2 {2, 4, 5} (by decide) (by decide)
    let l4 : AbstractSimplicialComplex.RealizationCell prismTwoPorts 2 :=
      mkCell2 {2, 0, 5} (by decide) (by decide)
    let l5 : AbstractSimplicialComplex.RealizationCell prismTwoPorts 2 :=
      mkCell2 {0, 5, 3} (by decide) (by decide)
    have h01 : (dualGraph prismTwoPorts).Adj l0 l1 := dualGraph_adj_of_inter_card (by decide)
    have h12 : (dualGraph prismTwoPorts).Adj l1 l2 := dualGraph_adj_of_inter_card (by decide)
    have h23 : (dualGraph prismTwoPorts).Adj l2 l3 := dualGraph_adj_of_inter_card (by decide)
    have h34 : (dualGraph prismTwoPorts).Adj l3 l4 := dualGraph_adj_of_inter_card (by decide)
    have h05 : (dualGraph prismTwoPorts).Adj l0 l5 := dualGraph_adj_of_inter_card (by decide)
    have hreach : ∀ t : AbstractSimplicialComplex.RealizationCell prismTwoPorts 2,
        (dualGraph prismTwoPorts).Reachable l0 t := by
      intro t
      have ht := mem_facets_iff_of_card_three prismLateralFacets_card_three t
      have hcast : ∀ s : AbstractSimplicialComplex.RealizationCell prismTwoPorts 2,
          t.1.1 = s.1.1 → t = s := fun s hs => Subtype.ext (Subtype.ext hs)
      simp only [prismLateralFacets, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h | h | h | h
      · rw [hcast l0 h]
      · rw [hcast l1 h]; exact h01.reachable
      · rw [hcast l2 h]; exact h01.reachable.trans h12.reachable
      · rw [hcast l3 h]; exact (h01.reachable.trans h12.reachable).trans h23.reachable
      · rw [hcast l4 h]
        exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
      · rw [hcast l5 h]; exact h05.reachable
    have : Nonempty (AbstractSimplicialComplex.RealizationCell prismTwoPorts 2) := ⟨l0⟩
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  have hgateO : IsTriangulated2ManifoldGate prismOnePort := by
    refine ⟨no_three_simplices_of_card_three prismOnePortFacets_card_three, ?_,
      isManifoldEdgeCondition_of_card_three prismOnePortFacets_card_three (by decide)⟩
    let l0 : AbstractSimplicialComplex.RealizationCell prismOnePort 2 :=
      mkCell2 {0, 1, 3} (by decide) (by decide)
    let l1 : AbstractSimplicialComplex.RealizationCell prismOnePort 2 :=
      mkCell2 {1, 3, 4} (by decide) (by decide)
    let l2 : AbstractSimplicialComplex.RealizationCell prismOnePort 2 :=
      mkCell2 {1, 2, 4} (by decide) (by decide)
    let l3 : AbstractSimplicialComplex.RealizationCell prismOnePort 2 :=
      mkCell2 {2, 4, 5} (by decide) (by decide)
    let l4 : AbstractSimplicialComplex.RealizationCell prismOnePort 2 :=
      mkCell2 {2, 0, 5} (by decide) (by decide)
    let l5 : AbstractSimplicialComplex.RealizationCell prismOnePort 2 :=
      mkCell2 {0, 5, 3} (by decide) (by decide)
    let bot : AbstractSimplicialComplex.RealizationCell prismOnePort 2 :=
      mkCell2 {3, 4, 5} (by decide) (by decide)
    have h01 : (dualGraph prismOnePort).Adj l0 l1 := dualGraph_adj_of_inter_card (by decide)
    have h12 : (dualGraph prismOnePort).Adj l1 l2 := dualGraph_adj_of_inter_card (by decide)
    have h23 : (dualGraph prismOnePort).Adj l2 l3 := dualGraph_adj_of_inter_card (by decide)
    have h34 : (dualGraph prismOnePort).Adj l3 l4 := dualGraph_adj_of_inter_card (by decide)
    have h05 : (dualGraph prismOnePort).Adj l0 l5 := dualGraph_adj_of_inter_card (by decide)
    have h1b : (dualGraph prismOnePort).Adj l1 bot := dualGraph_adj_of_inter_card (by decide)
    have hreach : ∀ t : AbstractSimplicialComplex.RealizationCell prismOnePort 2,
        (dualGraph prismOnePort).Reachable l0 t := by
      intro t
      have ht := mem_facets_iff_of_card_three prismOnePortFacets_card_three t
      have hcast : ∀ s : AbstractSimplicialComplex.RealizationCell prismOnePort 2,
          t.1.1 = s.1.1 → t = s := fun s hs => Subtype.ext (Subtype.ext hs)
      simp only [prismOnePortFacets, prismLateralFacets, Finset.mem_insert,
        Finset.mem_singleton] at ht
      rcases ht with h | h | h | h | h | h | h
      · rw [hcast bot h]; exact h01.reachable.trans h1b.reachable
      · rw [hcast l0 h]
      · rw [hcast l1 h]; exact h01.reachable
      · rw [hcast l2 h]; exact h01.reachable.trans h12.reachable
      · rw [hcast l3 h]; exact (h01.reachable.trans h12.reachable).trans h23.reachable
      · rw [hcast l4 h]
        exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
      · rw [hcast l5 h]; exact h05.reachable
    have : Nonempty (AbstractSimplicialComplex.RealizationCell prismOnePort 2) := ⟨l0⟩
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  have hgateC : IsTriangulated2ManifoldGate prismClosed := by
    refine ⟨no_three_simplices_of_card_three prismClosedFacets_card_three, ?_,
      isManifoldEdgeCondition_of_card_three prismClosedFacets_card_three (by decide)⟩
    let l0 : AbstractSimplicialComplex.RealizationCell prismClosed 2 :=
      mkCell2 {0, 1, 3} (by decide) (by decide)
    let l1 : AbstractSimplicialComplex.RealizationCell prismClosed 2 :=
      mkCell2 {1, 3, 4} (by decide) (by decide)
    let l2 : AbstractSimplicialComplex.RealizationCell prismClosed 2 :=
      mkCell2 {1, 2, 4} (by decide) (by decide)
    let l3 : AbstractSimplicialComplex.RealizationCell prismClosed 2 :=
      mkCell2 {2, 4, 5} (by decide) (by decide)
    let l4 : AbstractSimplicialComplex.RealizationCell prismClosed 2 :=
      mkCell2 {2, 0, 5} (by decide) (by decide)
    let l5 : AbstractSimplicialComplex.RealizationCell prismClosed 2 :=
      mkCell2 {0, 5, 3} (by decide) (by decide)
    let bot : AbstractSimplicialComplex.RealizationCell prismClosed 2 :=
      mkCell2 {3, 4, 5} (by decide) (by decide)
    let top : AbstractSimplicialComplex.RealizationCell prismClosed 2 :=
      mkCell2 {0, 1, 2} (by decide) (by decide)
    have h01 : (dualGraph prismClosed).Adj l0 l1 := dualGraph_adj_of_inter_card (by decide)
    have h12 : (dualGraph prismClosed).Adj l1 l2 := dualGraph_adj_of_inter_card (by decide)
    have h23 : (dualGraph prismClosed).Adj l2 l3 := dualGraph_adj_of_inter_card (by decide)
    have h34 : (dualGraph prismClosed).Adj l3 l4 := dualGraph_adj_of_inter_card (by decide)
    have h05 : (dualGraph prismClosed).Adj l0 l5 := dualGraph_adj_of_inter_card (by decide)
    have h1b : (dualGraph prismClosed).Adj l1 bot := dualGraph_adj_of_inter_card (by decide)
    have h0t : (dualGraph prismClosed).Adj l0 top := dualGraph_adj_of_inter_card (by decide)
    have hreach : ∀ t : AbstractSimplicialComplex.RealizationCell prismClosed 2,
        (dualGraph prismClosed).Reachable l0 t := by
      intro t
      have ht := mem_facets_iff_of_card_three prismClosedFacets_card_three t
      have hcast : ∀ s : AbstractSimplicialComplex.RealizationCell prismClosed 2,
          t.1.1 = s.1.1 → t = s := fun s hs => Subtype.ext (Subtype.ext hs)
      simp only [prismClosedFacets, prismOnePortFacets, prismLateralFacets, Finset.mem_insert,
        Finset.mem_singleton] at ht
      rcases ht with h | h | h | h | h | h | h | h
      · rw [hcast top h]; exact h0t.reachable
      · rw [hcast bot h]; exact h01.reachable.trans h1b.reachable
      · rw [hcast l0 h]
      · rw [hcast l1 h]; exact h01.reachable
      · rw [hcast l2 h]; exact h01.reachable.trans h12.reachable
      · rw [hcast l3 h]; exact (h01.reachable.trans h12.reachable).trans h23.reachable
      · rw [hcast l4 h]
        exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
      · rw [hcast l5 h]; exact h05.reachable
    have : Nonempty (AbstractSimplicialComplex.RealizationCell prismClosed 2) := ⟨l0⟩
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  exact ⟨hgateC, hconnC, hgateO, hconnO, hgateT, hconnT⟩

/-- **P3 concrete shell Betti profiles across `b = 0, 1, 2` open ports** (`main.tex:1057`,
`main.tex:1136-1138`):
* `prismClosed` (`b = 0`): `(β_0, β_1, β_2) = (1, 0, 1)`;
* `prismOnePort` (`b = 1`): `(β_0, β_1, β_2) = (1, 0, 0)`;
* `prismTwoPorts` (`b = 2`): `(β_0, β_1, β_2) = (1, 1, 0)`. -/
theorem p3_prism_port_transitions :
    (simplicialBetti prismClosed (ZMod 2) 0 = 1 ∧
      simplicialBetti prismClosed (ZMod 2) 1 = 0 ∧
      simplicialBetti prismClosed (ZMod 2) 2 = 1) ∧
    (simplicialBetti prismOnePort (ZMod 2) 0 = 1 ∧
      simplicialBetti prismOnePort (ZMod 2) 1 = 0 ∧
      simplicialBetti prismOnePort (ZMod 2) 2 = 0) ∧
    (simplicialBetti prismTwoPorts (ZMod 2) 0 = 1 ∧
      simplicialBetti prismTwoPorts (ZMod 2) 1 = 1 ∧
      simplicialBetti prismTwoPorts (ZMod 2) 2 = 0) := by
  obtain ⟨hgateC, hconnC, hgateO, hconnO, hgateT, hconnT⟩ := prism_gates_and_connected
  obtain ⟨⟨_, _, _, hcb, hcchi⟩, ⟨_, _, _, hob, hochi⟩, ⟨_, _, _, htb, htchi⟩⟩ := prism_counts
  have hC := closed_surface_betti_profile prismClosed hgateC hconnC 0 (by simpa using hcchi) hcb
  have hO := genus_zero_betti_profile prismOnePort hgateO hconnO 1 (by simpa using hochi)
    (by simp [hob])
  have hT := genus_zero_betti_profile prismTwoPorts hgateT hconnT 2 (by simpa using htchi)
    (by simp [htb])
  refine ⟨⟨hC.1, by simpa using hC.2.1, hC.2.2⟩, ⟨hO.1, ?_, by simpa using hO.2.2⟩,
    ⟨hT.1, ?_, by simpa using hT.2.2⟩⟩
  · have h := hO.2.1; norm_num at h; omega
  · have h := hT.2.1; norm_num at h; omega

end BenchmarkP3

/-! ### Simplicial Realization of the Case-1 Localized Reduction Counterexample and Repair -/

section TriangleWitness

/-- The `1`-dimensional boundary of a triangle on `Fin 3` (`3` vertices, `3` edges, no `2`-face). -/
def triangleBoundaryComplex : AbstractSimplicialComplex (Fin 3) :=
  complexOfFacets {{0, 2}, {1, 2}, {0, 1}} (by decide)

/-- Canonical vertex cell of `triangleBoundaryComplex` indexed by `Fin 3`. -/
def triangleVertex (r : Fin 3) :
    AbstractSimplicialComplex.RealizationCell triangleBoundaryComplex 0 :=
  ⟨⟨{r}, Finset.singleton_nonempty r, by fin_cases r <;> decide⟩, Finset.card_singleton r⟩

/-- Canonical edge cell of `triangleBoundaryComplex` ordered `e₀ = {0, 2}`, `e₁ = {1, 2}`,
`e₂ = {0, 1}`. -/
def triangleEdge : Fin 3 → AbstractSimplicialComplex.RealizationCell triangleBoundaryComplex 1
  | 0 => ⟨⟨{0, 2}, by decide, by decide⟩, by decide⟩
  | 1 => ⟨⟨{1, 2}, by decide, by decide⟩, by decide⟩
  | 2 => ⟨⟨{0, 1}, by decide, by decide⟩, by decide⟩

private theorem zmod2_eq_of_eq_one_iff {x y : ZMod 2} (h : x = 1 ↔ y = 1) : x = y := by
  revert x y h
  decide

/-- The `ZMod 2` simplicial boundary matrix `∂_1` of `triangleBoundaryComplex` agrees entrywise
with `triangleBoundary₁` (`main.tex:575`). -/
theorem triangleBoundaryComplex_boundaryMatrix (r c : Fin 3) :
    boundaryMatrix triangleBoundaryComplex (ZMod 2) 0 (triangleVertex r) (triangleEdge c) =
      triangleBoundary₁ r c := by
  apply zmod2_eq_of_eq_one_iff
  rw [boundaryMatrix_apply_zmod2, triangleBoundary₁_eq_one_iff]
  fin_cases r <;> fin_cases c <;> simp [triangleVertex, triangleEdge]

/-- Non-degenerate witness that the repaired dependency-cone `localizedUpdate` recovers the exact
rank `2` of `triangleBoundary₁Deleted` after deleting edge `e₀ = {0, 2}`, whereas naive
pivot-only replacement (`naiveReplaceCol`) produces `1 ≠ 2` (`main.tex:575`). -/
theorem triangle_localizedUpdate_repairs_rank :
    let st0 := fullReduce triangleBoundary₁
    let res := localizedUpdate (B' := triangleBoundary₁Deleted) st0.1 {0}
      (fun _ hj => triangleBoundary₁Deleted_col_eq hj)
    pivotCount res.1.low = 2 ∧
    pivotCount res.1.low = triangleBoundary₁Deleted.rank := by
  intro st0 res
  have hrk := localizedUpdate_rank_eq_pivotCount (B' := triangleBoundary₁Deleted) st0.1 {0}
    (fun _ hj => triangleBoundary₁Deleted_col_eq hj)
  have h2 : triangleBoundary₁Deleted.rank = 2 := naive_localized_update_rank_mismatch.2.2.2.2.1
  exact ⟨hrk.symm.trans h2, hrk.symm⟩

end TriangleWitness

end Papers.arxiv_2508_14429
