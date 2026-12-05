module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Murff and Xerxes D. Arsiwalla,
"Upper Bounds on the Chromatic Index of Linear Hypergraphs", arXiv:2510.07494 (v1),
https://arxiv.org/abs/2510.07494v1. Original paper copyright (c) 2025 Thomas Murff and
Xerxes D. Arsiwalla, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.BergeFuredi
public import Papers.arxiv_2510_07494.GroupBound

/-!
# Combinatorial Upper Bounds on the Chromatic Index of Linear Hypergraphs

This module formalizes the combinatorial framework, vertex-subset colorings, incidence and
color-subset quotients, derived hypergraphs, upper bounds on the chromatic index, and sufficient
conditions for the Berge--Füredi bound from Sections 1 and 4 of Thomas Murff and Xerxes D.
Arsiwalla, *Upper Bounds on the Chromatic Index of Linear Hypergraphs* (`arXiv:2510.07494v1`).

All declarations in this module live in `namespace Papers.arxiv_2510_07494`.

## Main declarations

- **Induced vertex-subset coloring, incidence quotient, and base cases**: `cStar`,
  `IsProperEdgeColoring.ncard_cStar_eq_degree`, `IsProperEdgeColoring.ncard_cStar_le_maxDegree`,
  `IncRel`, `incRel_equivalence`, `IncQuot`, `cStarQuot`,
  `chromaticIndex_eq_maxDegree_and_lt_of_cStarQuot_eq_univ`,
  `chromaticIndex_le_twoSectionMaxDegree_add_one_of_ncard_compl_le_one`.
- **Outside-color set $\Omega$, quotient $\Omega/\theta$, and color-pair witness**:
  `omegaSet`, `OmegaType`, `ThetaRel`, `thetaRel_equivalence`, `ThetaQuot`, `cStarTheta`,
  `cStarTheta_injective`, `IsMinimalProperEdgeColoring.exists_inter_of_ne`,
  `exists_thetaQuot_pair_subset_cStarTheta`.
- **Refined set $\Gamma_{c_0}$, derived color hypergraph $H^*_{\Gamma_{c_0}}$, and bounds**:
  `gammaSet`, `derivedColorHypergraph`, `derivedColorHypergraph_maxDegree_eq_ncard_gammaSet`,
  `derivedColorHypergraph_twoSectionMaxDegree_add_one`,
  `chromaticIndex_le_ncard_cStar_add_ncard_vertexSet_derivedColor`,
  `not_forall_chromaticIndex_le_ncard_cStar_add_ncard_vertexSet_derivedColor_singleton`,
  `chromaticIndex_le_ncard_cStar_add_twoSectionMaxDegree_derivedColor_add_one`,
  `chromaticIndex_le_ncard_cStar_add_maxDegree_sub_one_mul_gamma_add_one`,
  `two_le_minRank_of_notMem_cStarQuot`, `chromaticIndex_add_ncard_gamma_le`,
  `chromaticIndex_le_twoSectionMaxDegree_add_one_of_ncard_gamma_le`.
- **Derived hypergraph $H_\Gamma$ and Helly / clique sufficient conditions**:
  `derivedHellyHypergraph`, `pairwise_inter_nonempty_derivedHellyHypergraph`,
  `isHelly_derivedHellyHypergraph_of_subset_cStar`,
  `chromaticIndex_le_twoSectionMaxDegree_add_one_of_isHelly_derivedHelly`,
  `natCard_le_twoSectionMaxDegree_add_one_of_clique_gt`,
  `chromaticIndex_le_twoSectionMaxDegree_add_one_of_clique_gt`.

## Source correspondence

Corresponds to `main.tex` (Sections 1 and 4):
- Section 1 (lines 101--120): `chromaticIndex_add_ncard_gamma_le`,
  `chromaticIndex_le_twoSectionMaxDegree_add_one_of_isHelly_derivedHelly`, `\label{cor:gamma-tau}`
  (`chromaticIndex_le_twoSectionMaxDegree_add_one_of_clique_gt`,
  `natCard_le_twoSectionMaxDegree_add_one_of_clique_gt`).
- Section 4 (lines 274--343): `cStar`, `IncRel`, `incRel_equivalence`, `cStarQuot`,
  `chromaticIndex_eq_maxDegree_and_lt_of_cStarQuot_eq_univ`,
  `chromaticIndex_le_twoSectionMaxDegree_add_one_of_ncard_compl_le_one`, `omegaSet`, `ThetaRel`,
  `thetaRel_equivalence`, `cStarTheta`, `exists_thetaQuot_pair_subset_cStarTheta`.
- Section 4 (lines 346--475): `gammaSet`, `derivedColorHypergraph`,
  `derivedColorHypergraph_twoSectionMaxDegree_add_one`,
  `chromaticIndex_le_ncard_cStar_add_ncard_vertexSet_derivedColor`,
  `chromaticIndex_le_ncard_cStar_add_twoSectionMaxDegree_derivedColor_add_one`,
  `chromaticIndex_le_ncard_cStar_add_maxDegree_sub_one_mul_gamma_add_one`,
  `chromaticIndex_add_ncard_gamma_le`,
  `chromaticIndex_le_twoSectionMaxDegree_add_one_of_ncard_gamma_le`, `derivedHellyHypergraph`,
  `pairwise_inter_nonempty_derivedHellyHypergraph`,
  `isHelly_derivedHellyHypergraph_of_subset_cStar`,
  `chromaticIndex_le_twoSectionMaxDegree_add_one_of_isHelly_derivedHelly`,
  `chromaticIndex_le_twoSectionMaxDegree_add_one_of_clique_gt`.

## Formalization Notes

Formalization notes:
1. In Section 4 (lines 373--379), the vertex-count inequality
   $q(V, E) \le |\bar{C}^*([v]_\sim)| + |V(H^*_{\Gamma_{c_0}})|$ relies on the assumption at line
   334 that a second color $c_1 \ne c_0$ lies outside $\bar{C}^*([v]_\sim)$. When
   $C \setminus \bar{C}^*([v]_\sim) = \{c_0\}$ is a singleton, $\Gamma_{c_0} = \emptyset$ and
   $V(H^*_{\Gamma_{c_0}}) = \emptyset$, failing on $K_3$ (`3 ≤ 2 + 0`, see
   `not_forall_chromaticIndex_le_ncard_cStar_add_ncard_vertexSet_derivedColor_singleton`). The
   subsequent $+ 1$ bounds hold unconditionally for every $c_0 \notin \bar{C}^*([v]_\sim)$.
2. In Section 4 (lines 357 and 387), $\Delta(H^*_{\Gamma_{c_0}}) = |\Gamma_{c_0}|$ holds for all
   $c_0 \notin \bar{C}^*([v]_\sim)$, whereas
   $\Delta([H^*_{\Gamma_{c_0}}]_2) + 1 = |V(H^*_{\Gamma_{c_0}})|$ holds when $\Gamma_{c_0}$ is
   nonempty (formalized in `derivedColorHypergraph_twoSectionMaxDegree_add_one`).
3. In Section 1 and Section 4 (lines 311, 398, 467), the proofs bound
   $|\bar{C}^*([v]_\sim)| \le \Delta(V, E)$ for an arbitrary $v : V$; the formalized theorems apply
   to any $v : V$, and in particular when $\deg_2(v) = \Delta([H]_2)$.
-/

@[expose] public section

namespace Papers.arxiv_2510_07494

open scoped Finset Hypergraph
open Hypergraph

/-! ### 1. Induced Vertex-Subset Coloring `cStar` and Incidence Quotient `IncQuot` -/

section CStarAndIncQuot

variable {V C : Type*}

/-- The induced vertex-subset coloring $\bar{C}^*(u) \subseteq C$ sending `u : V` to the set of
colors of all hyperedges in `E(H)` incident to `u`. -/
def cStar (H : Hypergraph V) (c : E(H) → C) (u : V) : Set C :=
  {col : C | ∃ e : E(H), u ∈ (e : Set V) ∧ c e = col}

/-- Definitional unfolding of `cStar`. -/
lemma cStar_def (H : Hypergraph V) (c : E(H) → C) (u : V) :
    cStar H c u = {col : C | ∃ e : E(H), u ∈ (e : Set V) ∧ c e = col} := rfl

@[simp, grind =] theorem mem_cStar_iff {H : Hypergraph V} {c : E(H) → C} {u : V} {col : C} :
    col ∈ cStar H c u ↔ ∃ e : E(H), u ∈ (e : Set V) ∧ c e = col := Iff.rfl

/-- Every vertex outside `V(H)` has empty induced color set `cStar H c u = ∅`. -/
theorem cStar_eq_empty_of_notMem {H : Hypergraph V} {c : E(H) → C} {u : V} (hu : u ∉ V(H)) :
    cStar H c u = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨e, hue, _⟩ ↦
    hu (H.mem_vertexSet_of_mem_edgeSet e.2 hue)

/-- Under a proper edge coloring `c` on a hypergraph with finite vertex set `V(H)`, the number of
colors incident to `u` equals `H.degree u`. -/
theorem IsProperEdgeColoring.ncard_cStar_eq_degree {H : Hypergraph V} (hV : V(H).Finite)
    {c : E(H) → C} (hc : H.IsProperEdgeColoring c) (u : V) :
    (cStar H c u).ncard = H.degree u := by
  have hfinI : Finite ↥(H.incEdges u) := (H.finite_incEdges hV u).to_subtype
  let φ : ↥(H.incEdges u) → ↥(cStar H c u) := fun e ↦
    ⟨c ⟨e.1, (mem_incEdges_iff.mp e.2).1⟩, ⟨e.1, (mem_incEdges_iff.mp e.2).1⟩,
      (mem_incEdges_iff.mp e.2).2, rfl⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun e₁ e₂ hEq ↦ Subtype.ext (by_contra fun hne ↦ ?_), fun ⟨col, e, hue, hce⟩ ↦ ?_⟩
    · have hadj : H.lineGraph.Adj ⟨e₁.1, (mem_incEdges_iff.mp e₁.2).1⟩
          ⟨e₂.1, (mem_incEdges_iff.mp e₂.2).1⟩ :=
        lineGraph_adj.mpr ⟨fun h ↦ hne (congrArg (Subtype.val : E(H) → Set V) h), u,
          (mem_incEdges_iff.mp e₁.2).2, (mem_incEdges_iff.mp e₂.2).2⟩
      exact isProperEdgeColoring_iff.mp hc hadj (congrArg Subtype.val hEq)
    · exact ⟨⟨e.1, mem_incEdges_iff.mpr ⟨e.2, hue⟩⟩, Subtype.ext hce⟩
  have _ : (cStar H c u).Finite := Set.finite_coe_iff.mp (Finite.of_surjective φ hbij.2)
  rw [degree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

/-- Under a proper edge coloring `c` on a hypergraph with finite vertex set `V(H)`, every vertex
`u : V` satisfies `(cStar H c u).ncard ≤ H.maxDegree`. -/
theorem IsProperEdgeColoring.ncard_cStar_le_maxDegree {H : Hypergraph V} (hV : V(H).Finite)
    {c : E(H) → C} (hc : H.IsProperEdgeColoring c) (u : V) :
    (cStar H c u).ncard ≤ H.maxDegree := by
  rw [IsProperEdgeColoring.ncard_cStar_eq_degree hV hc u]
  by_cases hu : u ∈ V(H)
  · exact H.degree_le_maxDegree hV hu
  · rw [H.degree_eq_zero_of_notMem hu]; exact Nat.zero_le _

/-- The vertex incidence equivalence relation `v₁ ∼ v₂` on `V`, identifying vertices incident to
the same set of hyperedges of `H`. -/
def IncRel (H : Hypergraph V) (v₁ v₂ : V) : Prop :=
  H.incEdges v₁ = H.incEdges v₂

/-- Definitional unfolding of `IncRel`. -/
lemma incRel_def (H : Hypergraph V) (v₁ v₂ : V) :
    IncRel H v₁ v₂ ↔ H.incEdges v₁ = H.incEdges v₂ := Iff.rfl

@[simp, grind =] theorem incRel_iff {H : Hypergraph V} {v₁ v₂ : V} :
    IncRel H v₁ v₂ ↔ H.incEdges v₁ = H.incEdges v₂ := Iff.rfl

/-- `IncRel H` is an equivalence relation on `V`. -/
theorem incRel_equivalence (H : Hypergraph V) : Equivalence (IncRel H) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid on `V` associated to `IncRel H`. -/
def incSetoid (H : Hypergraph V) : Setoid V :=
  ⟨IncRel H, incRel_equivalence H⟩

/-- The incidence quotient `V / ∼` of vertices modulo `incSetoid H`. -/
abbrev IncQuot (H : Hypergraph V) := Quotient (incSetoid H)

/-- The induced color-subset map $\bar{C}^* : V/\!\sim \to \mathcal{P}(C)$ descended to
`IncQuot H`. -/
def cStarQuot (H : Hypergraph V) (c : E(H) → C) : IncQuot H → Set C :=
  Quotient.lift (cStar H c) fun u₁ u₂ (h : H.incEdges u₁ = H.incEdges u₂) ↦ Set.ext fun _ ↦
    ⟨fun ⟨e, hu₁, hce⟩ ↦
      ⟨e, (mem_incEdges_iff.mp (h ▸ mem_incEdges_iff.mpr ⟨e.2, hu₁⟩)).2, hce⟩,
    fun ⟨e, hu₂, hce⟩ ↦
      ⟨e, (mem_incEdges_iff.mp (h.symm ▸ mem_incEdges_iff.mpr ⟨e.2, hu₂⟩)).2, hce⟩⟩

@[simp, grind =] theorem cStarQuot_mk (H : Hypergraph V) (c : E(H) → C) (u : V) :
    cStarQuot H c ⟦u⟧ = cStar H c u := rfl

/-- Under a proper edge coloring `c` on a hypergraph with finite vertex set `V(H)`, every class
`q : IncQuot H` satisfies `(cStarQuot H c q).ncard ≤ H.maxDegree`. -/
theorem IsProperEdgeColoring.ncard_cStarQuot_le_maxDegree {H : Hypergraph V} (hV : V(H).Finite)
    {c : E(H) → C} (hc : H.IsProperEdgeColoring c) (q : IncQuot H) :
    (cStarQuot H c q).ncard ≤ H.maxDegree :=
  Quotient.inductionOn q fun u ↦ IsProperEdgeColoring.ncard_cStar_le_maxDegree hV hc u

end CStarAndIncQuot

/-! ### 2. All-Color and Single-Missing-Color Base Cases -/

section BaseCases

variable {V C : Type*} [Finite V]

private lemma finite_color_of_isMinimalProperEdgeColoring {U D : Type*} {H : Hypergraph U}
    (hE : E(H).Finite) {c : E(H) → D} (hc : IsMinimalProperEdgeColoring H c) : Finite D := by
  have _ : Finite E(H) := hE.to_subtype
  exact Finite.of_surjective c hc.surjective

private lemma maxDegree_le_twoSectionMaxDegree_of_isLinear_of_isLoopless {H : Hypergraph V}
    (hlin : H.IsLinear) (hloop : H.IsLoopless) :
    H.maxDegree ≤ H.twoSectionMaxDegree := by
  have hV : V(H).Finite := Set.toFinite V(H)
  rcases E(H).eq_empty_or_nonempty with hemp | hne
  · have hdeg0 : ∀ u : V, H.degree u = 0 := fun u ↦ by
      rw [degree_def, show H.incEdges u = ∅ by ext e; simp [hemp], Set.ncard_empty]
    have hmax0 : H.maxDegree = 0 :=
      Nat.eq_zero_of_le_zero <| csSup_le' <| by rintro _ ⟨u, _, rfl⟩; simp [hdeg0 u]
    rw [hmax0]; exact Nat.zero_le _
  · have h2 : 2 ≤ H.minRank := H.two_le_minRank_of_finite_vertexSet hV hloop hne
    have h1 : 1 * H.maxDegree ≤ (H.minRank - 1) * H.maxDegree :=
      Nat.mul_le_mul_right _ (by omega)
    rw [one_mul] at h1
    exact h1.trans (hlin.minRank_sub_one_mul_maxDegree_le_twoSectionMaxDegree hV)

/-- **All-color base case.** If a minimal proper edge coloring `c` of a finite linear loopless
hypergraph `H` assigns every color in `C` to hyperedges incident to `[v]∼`, then
`H.chromaticIndex = H.maxDegree` and `H.chromaticIndex < H.twoSectionMaxDegree + 1`. -/
theorem chromaticIndex_eq_maxDegree_and_lt_of_cStarQuot_eq_univ {H : Hypergraph V}
    (hlin : H.IsLinear) (hloop : H.IsLoopless) {c : E(H) → C}
    (hc : IsMinimalProperEdgeColoring H c) {v : V}
    (hall : cStarQuot H c ⟦v⟧ = Set.univ) :
    H.chromaticIndex = H.maxDegree ∧ H.chromaticIndex < H.twoSectionMaxDegree + 1 := by
  have hV : V(H).Finite := Set.toFinite V(H)
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have _ : Finite C := finite_color_of_isMinimalProperEdgeColoring hE hc
  have hχ_le_deg : H.chromaticIndex ≤ H.maxDegree := by
    rw [← hc.natCard_eq, ← Set.ncard_univ, ← hall]
    exact IsProperEdgeColoring.ncard_cStarQuot_le_maxDegree hV hc.isProperEdgeColoring ⟦v⟧
  have hdeg_le_χ : H.maxDegree ≤ H.chromaticIndex := by
    rw [maxDegree_def]; refine csSup_le' ?_
    rintro _ ⟨u, _, rfl⟩
    rw [← IsProperEdgeColoring.ncard_cStar_eq_degree hV hc.isProperEdgeColoring u,
      ← hc.natCard_eq, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  have heq : H.chromaticIndex = H.maxDegree := le_antisymm hχ_le_deg hdeg_le_χ
  have hmax_le : H.maxDegree ≤ H.twoSectionMaxDegree :=
    maxDegree_le_twoSectionMaxDegree_of_isLinear_of_isLoopless hlin hloop
  exact ⟨heq, by omega⟩

/-- **Single-missing-color base case.** If at most one color in `C` is absent from
`cStarQuot H c ⟦v⟧` under a minimal proper edge coloring `c` of a finite linear loopless
hypergraph `H`, then `H.chromaticIndex ≤ H.maxDegree + 1` and
`H.chromaticIndex ≤ H.twoSectionMaxDegree + 1`. -/
theorem chromaticIndex_le_twoSectionMaxDegree_add_one_of_ncard_compl_le_one {H : Hypergraph V}
    (hlin : H.IsLinear) (hloop : H.IsLoopless) {c : E(H) → C}
    (hc : IsMinimalProperEdgeColoring H c) {v : V}
    (hle : (Set.univ \ cStarQuot H c ⟦v⟧).ncard ≤ 1) :
    H.chromaticIndex ≤ H.maxDegree + 1 ∧ H.chromaticIndex ≤ H.twoSectionMaxDegree + 1 := by
  have hV : V(H).Finite := Set.toFinite V(H)
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have _ : Finite C := finite_color_of_isMinimalProperEdgeColoring hE hc
  have huniv : cStarQuot H c ⟦v⟧ ∪ (Set.univ \ cStarQuot H c ⟦v⟧) = (Set.univ : Set C) := by
    ext x; simp
  have hχ_le : H.chromaticIndex ≤ H.maxDegree + 1 :=
    calc H.chromaticIndex
        = (Set.univ : Set C).ncard := by rw [Set.ncard_univ, hc.natCard_eq]
      _ = (cStarQuot H c ⟦v⟧ ∪ (Set.univ \ cStarQuot H c ⟦v⟧)).ncard := by rw [huniv]
      _ ≤ (cStarQuot H c ⟦v⟧).ncard + (Set.univ \ cStarQuot H c ⟦v⟧).ncard :=
          Set.ncard_union_le _ _
      _ ≤ H.maxDegree + 1 :=
          Nat.add_le_add
            (IsProperEdgeColoring.ncard_cStarQuot_le_maxDegree hV hc.isProperEdgeColoring ⟦v⟧) hle
  have hmax_le : H.maxDegree ≤ H.twoSectionMaxDegree :=
    maxDegree_le_twoSectionMaxDegree_of_isLinear_of_isLoopless hlin hloop
  exact ⟨hχ_le, hχ_le.trans (Nat.add_le_add_right hmax_le 1)⟩

end BaseCases

/-! ### 3. Outside-Color Set `omegaSet`, Quotient `ThetaQuot`, and Color-Pair Intersection -/

section OmegaAndTheta

variable {V C : Type*}

/-- The set $\Omega \subseteq V/\!\sim$ of incidence classes carrying at least one color outside
`cStarQuot H c ⟦v⟧`. -/
def omegaSet (H : Hypergraph V) (c : E(H) → C) (v : V) : Set (IncQuot H) :=
  {q : IncQuot H | ∃ col ∈ cStarQuot H c q, col ∉ cStarQuot H c ⟦v⟧}

/-- Definitional unfolding of `omegaSet`. -/
lemma omegaSet_def (H : Hypergraph V) (c : E(H) → C) (v : V) :
    omegaSet H c v = {q : IncQuot H | ∃ col ∈ cStarQuot H c q, col ∉ cStarQuot H c ⟦v⟧} := rfl

@[simp, grind =] theorem mem_omegaSet_iff {H : Hypergraph V} {c : E(H) → C} {v : V}
    {q : IncQuot H} :
    q ∈ omegaSet H c v ↔ ∃ col ∈ cStarQuot H c q, col ∉ cStarQuot H c ⟦v⟧ := Iff.rfl

/-- Carrier subtype `↥(omegaSet H c v)` of outside-color incidence classes. -/
abbrev OmegaType (H : Hypergraph V) (c : E(H) → C) (v : V) := ↥(omegaSet H c v)

/-- Equivalence relation $\theta$ on `OmegaType H c v`, identifying classes with identical induced
color subsets `cStarQuot H c`. -/
def ThetaRel (H : Hypergraph V) (c : E(H) → C) (v : V) (x₁ x₂ : OmegaType H c v) : Prop :=
  cStarQuot H c x₁.1 = cStarQuot H c x₂.1

/-- Definitional unfolding of `ThetaRel`. -/
lemma thetaRel_def (H : Hypergraph V) (c : E(H) → C) (v : V) (x₁ x₂ : OmegaType H c v) :
    ThetaRel H c v x₁ x₂ ↔ cStarQuot H c x₁.1 = cStarQuot H c x₂.1 := Iff.rfl

@[simp, grind =] theorem thetaRel_iff {H : Hypergraph V} {c : E(H) → C} {v : V}
    {x₁ x₂ : OmegaType H c v} :
    ThetaRel H c v x₁ x₂ ↔ cStarQuot H c x₁.1 = cStarQuot H c x₂.1 := Iff.rfl

/-- `ThetaRel H c v` is an equivalence relation on `OmegaType H c v`. -/
theorem thetaRel_equivalence (H : Hypergraph V) (c : E(H) → C) (v : V) :
    Equivalence (ThetaRel H c v) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid on `OmegaType H c v` associated to `ThetaRel H c v`. -/
def thetaSetoid (H : Hypergraph V) (c : E(H) → C) (v : V) : Setoid (OmegaType H c v) :=
  ⟨ThetaRel H c v, thetaRel_equivalence H c v⟩

/-- The color-subset quotient $\Omega/\theta$ of `OmegaType H c v` modulo `thetaSetoid H c v`. -/
abbrev ThetaQuot (H : Hypergraph V) (c : E(H) → C) (v : V) := Quotient (thetaSetoid H c v)

/-- The induced color-subset map $\bar{C}^* : \Omega/\theta \to \mathcal{P}(C)$ descended to
`ThetaQuot H c v`. -/
def cStarTheta (H : Hypergraph V) (c : E(H) → C) (v : V) : ThetaQuot H c v → Set C :=
  Quotient.lift (fun x : OmegaType H c v ↦ cStarQuot H c x.1) fun _ _ h ↦ h

@[simp, grind =] theorem cStarTheta_mk (H : Hypergraph V) (c : E(H) → C) (v : V)
    (x : OmegaType H c v) :
    cStarTheta H c v ⟦x⟧ = cStarQuot H c x.1 := rfl

/-- `cStarTheta H c v` is injective on `ThetaQuot H c v`. -/
theorem cStarTheta_injective (H : Hypergraph V) (c : E(H) → C) (v : V) :
    Function.Injective (cStarTheta H c v) :=
  Quotient.ind₂ fun _ _ h ↦ Quotient.sound h

/-- Under a proper edge coloring `c` on a hypergraph with finite vertex set `V(H)`, every class
`z : ThetaQuot H c v` satisfies `(cStarTheta H c v z).ncard ≤ H.maxDegree`. -/
theorem IsProperEdgeColoring.ncard_cStarTheta_le_maxDegree {H : Hypergraph V} (hV : V(H).Finite)
    {c : E(H) → C} (hc : H.IsProperEdgeColoring c) (v : V) (z : ThetaQuot H c v) :
    (cStarTheta H c v z).ncard ≤ H.maxDegree :=
  Quotient.inductionOn z fun x ↦
    IsProperEdgeColoring.ncard_cStarQuot_le_maxDegree hV hc x.1

/-- On a finite vertex type `V`, the quotient `ThetaQuot H c v` is finite. -/
theorem finite_thetaQuot [Finite V] (H : Hypergraph V) (c : E(H) → C) (v : V) :
    Finite (ThetaQuot H c v) := by
  have _ : Finite (IncQuot H) :=
    Finite.of_surjective (Quotient.mk (incSetoid H)) Quotient.mk_surjective
  have _ : Finite (OmegaType H c v) := Subtype.finite
  exact Finite.of_surjective (Quotient.mk (thetaSetoid H c v)) Quotient.mk_surjective

/-- **Minimality color-pair intersection lemma.** In a minimal proper edge coloring `c : E(H) → C`
of a finite-edge hypergraph `H`, any two distinct colors `cᵢ ≠ c₀` appear on a pair of intersecting
hyperedges of `H`. -/
theorem IsMinimalProperEdgeColoring.exists_inter_of_ne {H : Hypergraph V} (hE : E(H).Finite)
    {c : E(H) → C} (hc : IsMinimalProperEdgeColoring H c) {c₀ cᵢ : C} (hne : cᵢ ≠ c₀) :
    ∃ (e₀ eᵢ : E(H)) (u : V), u ∈ (e₀ : Set V) ∩ (eᵢ : Set V) ∧ c e₀ = c₀ ∧ c eᵢ = cᵢ := by
  classical
  by_contra hno; push Not at hno
  have _ : Finite C := finite_color_of_isMinimalProperEdgeColoring hE hc
  let C' := ↥(Set.univ \ ({cᵢ} : Set C))
  let c' : E(H) → C' := fun e ↦
    if h : c e = cᵢ then ⟨c₀, ⟨trivial, hne.symm⟩⟩ else ⟨c e, ⟨trivial, h⟩⟩
  have hprop' : H.IsProperEdgeColoring c' := by
    rw [isProperEdgeColoring_iff]; intro e₁ e₂ hadj hEq
    obtain ⟨_, u, hu₁, hu₂⟩ := lineGraph_adj.mp hadj
    have hval := congrArg Subtype.val hEq; dsimp only [c'] at hval
    split_ifs at hval with h₁ h₂ h₂
    · exact isProperEdgeColoring_iff.mp hc.isProperEdgeColoring hadj (h₁.trans h₂.symm)
    · exact hno e₂ e₁ u ⟨hu₂, hu₁⟩ hval.symm h₁
    · exact hno e₁ e₂ u ⟨hu₁, hu₂⟩ hval h₂
    · exact isProperEdgeColoring_iff.mp hc.isProperEdgeColoring hadj hval
  have hχ_le : H.chromaticIndex ≤ Nat.card C' :=
    (chromaticIndex_le_natCard_range_of_isProperEdgeColoring hE hprop').trans
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  have hcardC' : Nat.card C' + 1 = Nat.card C := by
    rw [Nat.card_coe_set_eq,
      Set.ncard_sdiff_singleton_add_one (Set.mem_univ cᵢ) Set.finite_univ, Set.ncard_univ]
  rw [hc.natCard_eq] at hcardC'; omega

/-- **Color-pair witness in `ThetaQuot`.** Under a minimal proper edge coloring `c` on a finite
vertex type `V`, for any color `cᵢ ≠ c₀` with `cᵢ ∉ cStarQuot H c ⟦v⟧`, there exists `u ∈ V(H)`
whose incidence class belongs to `omegaSet H c v` and whose $\theta$-class contains `{c₀, cᵢ}` in
its `cStarTheta` image. -/
theorem exists_thetaQuot_pair_subset_cStarTheta [Finite V] {H : Hypergraph V} {c : E(H) → C}
    (hc : IsMinimalProperEdgeColoring H c) {v : V} {c₀ cᵢ : C} (hne : cᵢ ≠ c₀)
    (hcᵢ : cᵢ ∉ cStarQuot H c ⟦v⟧) :
    ∃ (u : V) (hu : (⟦u⟧ : IncQuot H) ∈ omegaSet H c v),
      u ∈ V(H) ∧ ({c₀, cᵢ} : Set C) ⊆ cStarTheta H c v ⟦⟨⟦u⟧, hu⟩⟧ := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  obtain ⟨e₀, eᵢ, u, ⟨hu₀, huᵢ⟩, hce₀, hceᵢ⟩ := hc.exists_inter_of_ne hE hne
  have hu_om : (⟦u⟧ : IncQuot H) ∈ omegaSet H c v := ⟨cᵢ, ⟨eᵢ, huᵢ, hceᵢ⟩, hcᵢ⟩
  refine ⟨u, hu_om, H.mem_vertexSet_of_mem_edgeSet e₀.2 hu₀, ?_⟩
  rw [cStarTheta_mk, cStarQuot_mk]
  rintro col (rfl | rfl) <;> [exact ⟨e₀, hu₀, hce₀⟩; exact ⟨eᵢ, huᵢ, hceᵢ⟩]

end OmegaAndTheta

/-! ### 4. Refined Set `gammaSet`, Derived Color Hypergraph, and Combinatorial Bounds -/

section GammaAndDerivedColor

variable {V C : Type*}

/-- The refined class set $\Gamma_{c_0} \subseteq \Omega/\theta$ consisting of $\theta$-classes
whose `cStarTheta` color subset contains `{c₀, cᵢ}` for some color `cᵢ ≠ c₀` absent from
`cStarQuot H c ⟦v⟧`. -/
def gammaSet (H : Hypergraph V) (c : E(H) → C) (v : V) (c₀ : C) : Set (ThetaQuot H c v) :=
  {z : ThetaQuot H c v |
    ∃ cᵢ : C, cᵢ ∉ cStarQuot H c ⟦v⟧ ∧ cᵢ ≠ c₀ ∧ ({c₀, cᵢ} : Set C) ⊆ cStarTheta H c v z}

/-- Definitional unfolding of `gammaSet`. -/
lemma gammaSet_def (H : Hypergraph V) (c : E(H) → C) (v : V) (c₀ : C) :
    gammaSet H c v c₀ = {z : ThetaQuot H c v |
      ∃ cᵢ : C, cᵢ ∉ cStarQuot H c ⟦v⟧ ∧ cᵢ ≠ c₀ ∧ ({c₀, cᵢ} : Set C) ⊆ cStarTheta H c v z} :=
  rfl

@[simp, grind =] theorem mem_gammaSet_iff {H : Hypergraph V} {c : E(H) → C} {v : V} {c₀ : C}
    {z : ThetaQuot H c v} :
    z ∈ gammaSet H c v c₀ ↔
      ∃ cᵢ : C, cᵢ ∉ cStarQuot H c ⟦v⟧ ∧ cᵢ ≠ c₀ ∧ ({c₀, cᵢ} : Set C) ⊆ cStarTheta H c v z :=
  Iff.rfl

/-- On a finite vertex type `V`, the refined class set `gammaSet H c v c₀` is finite. -/
theorem finite_gammaSet [Finite V] (H : Hypergraph V) (c : E(H) → C) (v : V) (c₀ : C) :
    (gammaSet H c v c₀).Finite := by
  have _ : Finite (ThetaQuot H c v) := finite_thetaQuot H c v
  exact Set.toFinite (gammaSet H c v c₀)

/-- The derived color hypergraph $H^*_{\Gamma_{c_0}}$ on `C`, with vertex set
`⋃ z ∈ gammaSet H c v c₀, cStarTheta H c v z` and hyperedges
`cStarTheta H c v '' gammaSet H c v c₀`. -/
def derivedColorHypergraph (H : Hypergraph V) (c : E(H) → C) (v : V) (c₀ : C) : Hypergraph C where
  vertexSet := ⋃ z ∈ gammaSet H c v c₀, cStarTheta H c v z
  edgeSet := cStarTheta H c v '' gammaSet H c v c₀
  subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨z, hz, rfl⟩; exact Set.subset_biUnion_of_mem hz

@[simp] theorem derivedColorHypergraph_vertexSet (H : Hypergraph V) (c : E(H) → C) (v : V)
    (c₀ : C) :
    V(derivedColorHypergraph H c v c₀) = ⋃ z ∈ gammaSet H c v c₀, cStarTheta H c v z := rfl

@[simp] theorem derivedColorHypergraph_edgeSet (H : Hypergraph V) (c : E(H) → C) (v : V)
    (c₀ : C) :
    E(derivedColorHypergraph H c v c₀) = cStarTheta H c v '' gammaSet H c v c₀ := rfl

/-- On a finite vertex type `V`, the vertex set of `derivedColorHypergraph H c v c₀` is finite. -/
theorem finite_vertexSet_derivedColorHypergraph [Finite V] (H : Hypergraph V) (c : E(H) → C)
    (v : V) (c₀ : C) : V(derivedColorHypergraph H c v c₀).Finite := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have hsub : V(derivedColorHypergraph H c v c₀) ⊆ Set.range c := by
    rw [derivedColorHypergraph_vertexSet]; refine Set.iUnion₂_subset fun z _ ↦ ?_
    refine Quotient.inductionOn z fun x ↦ ?_; rw [cStarTheta_mk]
    exact Quotient.inductionOn x.1 fun u col hcol ↦ by
      obtain ⟨e, _, rfl⟩ := mem_cStar_iff.mp hcol; exact ⟨e, rfl⟩
  have _ : Finite E(H) := hE.to_subtype
  exact (Set.finite_range c).subset hsub

/-- Because `cStarTheta H c v` is injective, `(derivedColorHypergraph H c v c₀).size` equals
`(gammaSet H c v c₀).ncard`. -/
theorem derivedColorHypergraph_size_eq_ncard_gammaSet (H : Hypergraph V) (c : E(H) → C) (v : V)
    (c₀ : C) : (derivedColorHypergraph H c v c₀).size = (gammaSet H c v c₀).ncard := by
  rw [size_def, derivedColorHypergraph_edgeSet,
    Set.ncard_image_of_injective _ (cStarTheta_injective H c v)]

/-- The derived color hypergraph `derivedColorHypergraph H c v c₀` is loopless. -/
theorem isLoopless_derivedColorHypergraph (H : Hypergraph V) (c : E(H) → C) (v : V) (c₀ : C) :
    (derivedColorHypergraph H c v c₀).IsLoopless := by
  rw [isLoopless_def, derivedColorHypergraph_edgeSet]; rintro _ ⟨z, hz, rfl⟩
  obtain ⟨cᵢ, _, hne, hsub⟩ := mem_gammaSet_iff.mp hz
  exact ⟨c₀, hsub (Set.mem_insert c₀ _), cᵢ,
    hsub (Set.mem_insert_of_mem c₀ (Set.mem_singleton cᵢ)), hne.symm⟩

private lemma mem_edge_derivedColorHypergraph_of_mem {H : Hypergraph V} {c : E(H) → C} {v : V}
    {c₀ : C} {e : Set C} (he : e ∈ E(derivedColorHypergraph H c v c₀)) : c₀ ∈ e := by
  rcases he with ⟨z, hz, rfl⟩
  obtain ⟨_, _, _, hsub⟩ := mem_gammaSet_iff.mp hz
  exact hsub (Set.mem_insert c₀ _)

/-- On a finite vertex type `V`, `(derivedColorHypergraph H c v c₀).maxDegree` equals
`(gammaSet H c v c₀).ncard`. -/
theorem derivedColorHypergraph_maxDegree_eq_ncard_gammaSet [Finite V] (H : Hypergraph V)
    (c : E(H) → C) (v : V) (c₀ : C) :
    (derivedColorHypergraph H c v c₀).maxDegree = (gammaSet H c v c₀).ncard := by
  set H' := derivedColorHypergraph H c v c₀
  have hV' : V(H').Finite := finite_vertexSet_derivedColorHypergraph H c v c₀
  have hE' : E(H').Finite := (finite_gammaSet H c v c₀).image (cStarTheta H c v)
  rcases (gammaSet H c v c₀).eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
  · have hVemp : V(H') = ∅ := by simp [H', hemp]
    simp [maxDegree_def, hemp, hVemp]
  · have hc₀V : c₀ ∈ V(H') := H'.mem_vertexSet_of_mem_edgeSet ⟨z₀, hz₀, rfl⟩
      (mem_edge_derivedColorHypergraph_of_mem ⟨z₀, hz₀, rfl⟩)
    have hinc_c₀ : H'.incEdges c₀ = E(H') :=
      Set.ext fun e ↦ ⟨fun h ↦ h.1, fun he ↦ ⟨he, mem_edge_derivedColorHypergraph_of_mem he⟩⟩
    have hdeg_c₀ : H'.degree c₀ = (gammaSet H c v c₀).ncard := by
      rw [degree_def, hinc_c₀, ← size_def, derivedColorHypergraph_size_eq_ncard_gammaSet H c v c₀]
    refine le_antisymm ?_ (hdeg_c₀ ▸ H'.degree_le_maxDegree hV' hc₀V)
    rw [maxDegree_def]; refine csSup_le' ?_; rintro _ ⟨col, _, rfl⟩
    rw [degree_def, ← hdeg_c₀, degree_def, hinc_c₀]
    exact Set.ncard_le_ncard (H'.incEdges_subset_edgeSet col) hE'

/-- When `gammaSet H c v c₀` is nonempty on a finite vertex type `V`, the color `c₀` belongs to
every hyperedge of `H' := derivedColorHypergraph H c v c₀`, so
`H'.twoSectionMaxDegree + 1 = V(H').ncard`. -/
theorem derivedColorHypergraph_twoSectionMaxDegree_add_one [Finite V] (H : Hypergraph V)
    (c : E(H) → C) (v : V) (c₀ : C) (hne : (gammaSet H c v c₀).Nonempty) :
    (derivedColorHypergraph H c v c₀).twoSectionMaxDegree + 1 =
      V(derivedColorHypergraph H c v c₀).ncard := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hneE' : E(derivedColorHypergraph H c v c₀).Nonempty :=
    ⟨cStarTheta H c v z₀, z₀, hz₀, rfl⟩
  have hcov' : V(derivedColorHypergraph H c v c₀) = ⋃₀ E(derivedColorHypergraph H c v c₀) := by
    ext col; simp
  exact (twoSectionMaxDegree_add_one_eq_ncard_vertexSet_of_forall_mem
    (finite_vertexSet_derivedColorHypergraph H c v c₀) hcov' hneE'
    (fun _ he ↦ mem_edge_derivedColorHypergraph_of_mem he)).2

/-- Under a proper edge coloring `c` on a finite vertex type `V`, the maximum rank of
`derivedColorHypergraph H c v c₀` is at most `H.maxDegree`. -/
theorem derivedColorHypergraph_maxRank_le_maxDegree [Finite V] {H : Hypergraph V} {c : E(H) → C}
    (hc : H.IsProperEdgeColoring c) (v : V) (c₀ : C) :
    (derivedColorHypergraph H c v c₀).maxRank ≤ H.maxDegree := by
  rw [maxRank_def, derivedColorHypergraph_edgeSet]; refine csSup_le' ?_
  rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
  exact IsProperEdgeColoring.ncard_cStarTheta_le_maxDegree (Set.toFinite V(H)) hc v z

/-- **Vertex-count upper bound via `derivedColorHypergraph`.** Under a minimal proper edge coloring
`c` on a finite vertex type `V`, if `c₀ ∉ cStarQuot H c ⟦v⟧` and there exists a color `c₁ ≠ c₀`
outside `cStarQuot H c ⟦v⟧`, then
`H.chromaticIndex ≤ (cStarQuot H c ⟦v⟧).ncard + V(derivedColorHypergraph H c v c₀).ncard`. -/
theorem chromaticIndex_le_ncard_cStar_add_ncard_vertexSet_derivedColor [Finite V]
    {H : Hypergraph V} {c : E(H) → C} (hc : IsMinimalProperEdgeColoring H c) {v : V} {c₀ : C}
    (hc₀ : c₀ ∉ cStarQuot H c ⟦v⟧) (hmore : ∃ c₁ : C, c₁ ∉ cStarQuot H c ⟦v⟧ ∧ c₁ ≠ c₀) :
    H.chromaticIndex ≤
      (cStarQuot H c ⟦v⟧).ncard + V(derivedColorHypergraph H c v c₀).ncard := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have _ : Finite C := finite_color_of_isMinimalProperEdgeColoring hE hc
  obtain ⟨c₁, hc₁, hc₁_ne⟩ := hmore
  obtain ⟨u₁, hu₁, _, hsub₁⟩ := exists_thetaQuot_pair_subset_cStarTheta hc hc₁_ne hc₁
  have hz₁ : (⟦⟨⟦u₁⟧, hu₁⟩⟧ : ThetaQuot H c v) ∈ gammaSet H c v c₀ := ⟨c₁, hc₁, hc₁_ne, hsub₁⟩
  have hcov : (Set.univ : Set C) =
      cStarQuot H c ⟦v⟧ ∪ V(derivedColorHypergraph H c v c₀) := by
    refine Set.Subset.antisymm (fun col _ ↦ ?_) (Set.subset_univ _)
    by_cases hmem : col ∈ cStarQuot H c ⟦v⟧
    · exact Or.inl hmem
    · refine Or.inr ?_; rw [derivedColorHypergraph_vertexSet, Set.mem_iUnion₂]
      by_cases hcol₀ : col = c₀
      · subst hcol₀; exact ⟨⟦⟨⟦u₁⟧, hu₁⟩⟧, hz₁, hsub₁ (Set.mem_insert _ _)⟩
      · obtain ⟨u, hu, _, hsub⟩ := exists_thetaQuot_pair_subset_cStarTheta hc hcol₀ hmem
        exact ⟨⟦⟨⟦u⟧, hu⟩⟧, ⟨col, hmem, hcol₀, hsub⟩,
          hsub (Set.mem_insert_of_mem _ (Set.mem_singleton col))⟩
  calc H.chromaticIndex
      = (Set.univ : Set C).ncard := by rw [Set.ncard_univ, hc.natCard_eq]
    _ = (cStarQuot H c ⟦v⟧ ∪ V(derivedColorHypergraph H c v c₀)).ncard := by rw [hcov]
    _ ≤ (cStarQuot H c ⟦v⟧).ncard + V(derivedColorHypergraph H c v c₀).ncard :=
        Set.ncard_union_le _ _

/-- **Singleton-missing-color counterexample on `K₃`.** On the complete `2`-uniform hypergraph on
`Fin 3` (`K₃`, which is linear and loopless with `chromaticIndex = 3` and
`twoSectionMaxDegree = 2`), there exist a minimal proper edge coloring `c : E(K₃) → Fin 3`, a
vertex `v : Fin 3` attaining `K₃.twoSectionDegree v = K₃.twoSectionMaxDegree`, and a missing color
`c₀ ∉ cStarQuot K₃ c ⟦v⟧` (with `Set.univ \ cStarQuot K₃ c ⟦v⟧ = {c₀}`) for which
`K₃.chromaticIndex ≤ (cStarQuot K₃ c ⟦v⟧).ncard + V(derivedColorHypergraph K₃ c v c₀).ncard`
fails (`3 ≤ 2 + 0`). -/
theorem not_forall_chromaticIndex_le_ncard_cStar_add_ncard_vertexSet_derivedColor_singleton :
    let K₃ := (TauCeti.UniformHypergraph.complete 2 (Fin 3)).toHypergraph
    K₃.IsLinear ∧ K₃.IsLoopless ∧
      ∃ (c : E(K₃) → Fin 3) (v : Fin 3) (c₀ : Fin 3),
        IsMinimalProperEdgeColoring K₃ c ∧
          K₃.twoSectionDegree v = K₃.twoSectionMaxDegree ∧
          c₀ ∉ cStarQuot K₃ c ⟦v⟧ ∧
          Set.univ \ cStarQuot K₃ c ⟦v⟧ = {c₀} ∧
          ¬ K₃.chromaticIndex ≤
            (cStarQuot K₃ c ⟦v⟧).ncard + V(derivedColorHypergraph K₃ c v c₀).ncard := by
  intro K₃
  have hlinU : (TauCeti.UniformHypergraph.complete 2 (Fin 3)).IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff]; intro e₁ he₁ e₂ he₂ hne
    refine Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hab ↦ hne ?_
    have hsub₁ : ({a, b} : Finset (Fin 3)) ⊆ e₁ := Finset.insert_subset_iff.mpr
      ⟨(Finset.mem_inter.mp ha).1, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hb).1⟩
    have hsub₂ : ({a, b} : Finset (Fin 3)) ⊆ e₂ := Finset.insert_subset_iff.mpr
      ⟨(Finset.mem_inter.mp ha).2, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hb).2⟩
    have heq₁ := Finset.eq_of_subset_of_card_le hsub₁
      (by rw [TauCeti.UniformHypergraph.mem_edges_complete.mp he₁, Finset.card_pair hab])
    have heq₂ := Finset.eq_of_subset_of_card_le hsub₂
      (by rw [TauCeti.UniformHypergraph.mem_edges_complete.mp he₂, Finset.card_pair hab])
    exact heq₁.symm.trans heq₂
  have hlin : K₃.IsLinear :=
    (TauCeti.UniformHypergraph.complete 2 (Fin 3)).isLinear_iff_toHypergraph.mp hlinU
  have hloop : K₃.IsLoopless :=
    (TauCeti.UniformHypergraph.complete 2 (Fin 3)).isUniform_toHypergraph.isLoopless (by decide)
  have hχ : K₃.chromaticIndex = 3 := by
    rw [(TauCeti.UniformHypergraph.complete 2 (Fin 3)).toHypergraph_chromaticIndex,
      TauCeti.UniformHypergraph.chromaticIndex_complete_two_fin_three]
  obtain ⟨c', hc'⟩ := exists_isMinimalProperEdgeColoring (H := K₃)
    (K₃.finite_edgeSet_of_finite_vertexSet (Set.toFinite _))
  let c : E(K₃) → Fin 3 := Fin.cast hχ ∘ c'
  have hc : IsMinimalProperEdgeColoring K₃ c :=
    ⟨isProperEdgeColoring_iff.mpr fun {_ _} hadj hEq ↦
        isProperEdgeColoring_iff.mp hc'.isProperEdgeColoring hadj
          ((Fin.castOrderIso hχ).injective hEq),
      (Fin.castOrderIso hχ).surjective.comp hc'.surjective, by rw [Nat.card_fin, hχ]⟩
  obtain ⟨v, _, hvmax⟩ := K₃.exists_twoSectionDegree_eq_twoSectionMaxDegree (Set.toFinite _)
    ⟨0, by simp [K₃]⟩
  have hcStar_card : (cStarQuot K₃ c ⟦v⟧).ncard = 2 := by
    rw [cStarQuot_mk,
      IsProperEdgeColoring.ncard_cStar_eq_degree (Set.toFinite _) hc.isProperEdgeColoring v,
      (TauCeti.UniformHypergraph.complete 2 (Fin 3)).toHypergraph_degree_eq_card_filter v,
      ← TauCeti.UniformHypergraph.incEdges_def, ← TauCeti.UniformHypergraph.degree_def,
      TauCeti.UniformHypergraph.degree_complete_two_fin_three v]
  have hcompl_card : (Set.univ \ cStarQuot K₃ c ⟦v⟧).ncard = 1 := by
    have huniv : cStarQuot K₃ c ⟦v⟧ ∪ (Set.univ \ cStarQuot K₃ c ⟦v⟧) = Set.univ := by ext x; simp
    have hdisj : Disjoint (cStarQuot K₃ c ⟦v⟧) (Set.univ \ cStarQuot K₃ c ⟦v⟧) :=
      disjoint_sdiff_self_right
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [huniv, Set.ncard_univ, Nat.card_fin, hcStar_card] at hadd; omega
  obtain ⟨c₀, hc₀_eq⟩ := Set.ncard_eq_one.mp hcompl_card
  have hc₀_notMem : c₀ ∉ cStarQuot K₃ c ⟦v⟧ := (hc₀_eq ▸ Set.mem_singleton c₀).2
  have hgamma_emp : gammaSet K₃ c v c₀ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨cᵢ, hcᵢ_not, hcᵢ_ne, _⟩ ↦ hcᵢ_ne <| by
      have hmem : cᵢ ∈ Set.univ \ cStarQuot K₃ c ⟦v⟧ := ⟨trivial, hcᵢ_not⟩
      rwa [hc₀_eq, Set.mem_singleton_iff] at hmem
  have hV_emp : V(derivedColorHypergraph K₃ c v c₀) = ∅ := by
    simp [derivedColorHypergraph_vertexSet, hgamma_emp]
  refine ⟨hlin, hloop, c, v, c₀, hc, hvmax, hc₀_notMem, hc₀_eq, ?_⟩
  rw [hχ, hcStar_card, hV_emp, Set.ncard_empty]; omega

/-- **Two-section upper bound via `derivedColorHypergraph`.** Under a minimal proper edge coloring
`c` on a finite vertex type `V`, for every missing color `c₀ ∉ cStarQuot H c ⟦v⟧`,
`H.chromaticIndex ≤
  (cStarQuot H c ⟦v⟧).ncard + (derivedColorHypergraph H c v c₀).twoSectionMaxDegree + 1`. -/
theorem chromaticIndex_le_ncard_cStar_add_twoSectionMaxDegree_derivedColor_add_one [Finite V]
    {H : Hypergraph V} {c : E(H) → C} (hc : IsMinimalProperEdgeColoring H c) {v : V} {c₀ : C}
    (hc₀ : c₀ ∉ cStarQuot H c ⟦v⟧) :
    H.chromaticIndex ≤
      (cStarQuot H c ⟦v⟧).ncard + (derivedColorHypergraph H c v c₀).twoSectionMaxDegree + 1 := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have _ : Finite C := finite_color_of_isMinimalProperEdgeColoring hE hc
  by_cases hmore : ∃ c₁ : C, c₁ ∉ cStarQuot H c ⟦v⟧ ∧ c₁ ≠ c₀
  · obtain ⟨c₁, hc₁, hc₁_ne⟩ := hmore
    obtain ⟨u₁, hu₁, _, hsub₁⟩ := exists_thetaQuot_pair_subset_cStarTheta hc hc₁_ne hc₁
    have hstar := derivedColorHypergraph_twoSectionMaxDegree_add_one H c v c₀
      ⟨⟦⟨⟦u₁⟧, hu₁⟩⟧, c₁, hc₁, hc₁_ne, hsub₁⟩
    have h411 := chromaticIndex_le_ncard_cStar_add_ncard_vertexSet_derivedColor hc hc₀
      ⟨c₁, hc₁, hc₁_ne⟩
    omega
  · push Not at hmore
    have hsub_compl : Set.univ \ cStarQuot H c ⟦v⟧ ⊆ {c₀} := fun col hcol ↦
      Set.mem_singleton_iff.mpr (hmore col hcol.2)
    have huniv : cStarQuot H c ⟦v⟧ ∪ (Set.univ \ cStarQuot H c ⟦v⟧) = Set.univ := by ext x; simp
    have hχ_le : H.chromaticIndex ≤ (cStarQuot H c ⟦v⟧).ncard + 1 :=
      calc H.chromaticIndex
          = (Set.univ : Set C).ncard := by rw [Set.ncard_univ, hc.natCard_eq]
        _ = (cStarQuot H c ⟦v⟧ ∪ (Set.univ \ cStarQuot H c ⟦v⟧)).ncard := by rw [huniv]
        _ ≤ (cStarQuot H c ⟦v⟧).ncard + (Set.univ \ cStarQuot H c ⟦v⟧).ncard :=
            Set.ncard_union_le _ _
        _ ≤ (cStarQuot H c ⟦v⟧).ncard + ({c₀} : Set C).ncard :=
            Nat.add_le_add_left (Set.ncard_le_ncard hsub_compl (Set.finite_singleton c₀)) _
        _ = (cStarQuot H c ⟦v⟧).ncard + 1 := by rw [Set.ncard_singleton]
    omega

/-- **Maximum-degree and `gammaSet` upper bound.** Under a minimal proper edge coloring `c` on a
finite vertex type `V`, for every missing color `c₀ ∉ cStarQuot H c ⟦v⟧`,
`H.chromaticIndex ≤ (cStarQuot H c ⟦v⟧).ncard + (H.maxDegree - 1) * (gammaSet H c v c₀).ncard + 1`.
-/
theorem chromaticIndex_le_ncard_cStar_add_maxDegree_sub_one_mul_gamma_add_one [Finite V]
    {H : Hypergraph V} {c : E(H) → C} (hc : IsMinimalProperEdgeColoring H c) {v : V} {c₀ : C}
    (hc₀ : c₀ ∉ cStarQuot H c ⟦v⟧) :
    H.chromaticIndex ≤
      (cStarQuot H c ⟦v⟧).ncard + (H.maxDegree - 1) * (gammaSet H c v c₀).ncard + 1 := by
  have h412 := chromaticIndex_le_ncard_cStar_add_twoSectionMaxDegree_derivedColor_add_one hc hc₀
  have hV' := finite_vertexSet_derivedColorHypergraph H c v c₀
  have hts_le :
      (derivedColorHypergraph H c v c₀).twoSectionMaxDegree ≤
        (H.maxDegree - 1) * (gammaSet H c v c₀).ncard :=
    calc (derivedColorHypergraph H c v c₀).twoSectionMaxDegree
        ≤ ((derivedColorHypergraph H c v c₀).maxRank - 1) *
            (derivedColorHypergraph H c v c₀).maxDegree :=
          (derivedColorHypergraph H c v c₀).twoSectionMaxDegree_le_maxRank_sub_one_mul_maxDegree
            hV'
      _ ≤ (H.maxDegree - 1) * (derivedColorHypergraph H c v c₀).maxDegree :=
          Nat.mul_le_mul_right _
            (Nat.sub_le_sub_right
              (derivedColorHypergraph_maxRank_le_maxDegree hc.isProperEdgeColoring v c₀) 1)
      _ = (H.maxDegree - 1) * (gammaSet H c v c₀).ncard := by
          rw [derivedColorHypergraph_maxDegree_eq_ncard_gammaSet H c v c₀]
  omega

/-- **Antirank lower bound from an inhabited color palette.** If a loopless hypergraph `H` on a
finite vertex type `V` admits a minimal proper edge coloring `c : E(H) → C` and `c₀ : C` is a
color (for instance any missing color `c₀ ∉ cStarQuot H c ⟦v⟧`), then `E(H)` is nonempty and
`2 ≤ H.minRank` (in particular, `0 < (H.minRank : ℝ) - 1`). -/
theorem two_le_minRank_of_notMem_cStarQuot [Finite V] {H : Hypergraph V} (hloop : H.IsLoopless)
    {c : E(H) → C} (hc : IsMinimalProperEdgeColoring H c) (c₀ : C) :
    2 ≤ H.minRank := by
  obtain ⟨e₀, _⟩ := hc.surjective c₀
  exact H.two_le_minRank_of_finite_vertexSet (Set.toFinite V(H)) hloop ⟨e₀.1, e₀.2⟩

/-- **Combinatorial Chromatic Index Bound.** For any finite linear loopless hypergraph `H`, any
minimal proper edge coloring `c : E(H) → C`, any vertex `v : V`, and any color
`c₀ ∉ cStarQuot H c ⟦v⟧`,
`(H.chromaticIndex : ℝ) + ((gammaSet H c v c₀).ncard : ℝ) ≤
  (((gammaSet H c v c₀).ncard : ℝ) + 1) / ((H.minRank : ℝ) - 1) * (H.twoSectionMaxDegree : ℝ) + 1`.
-/
theorem chromaticIndex_add_ncard_gamma_le [Finite V] {H : Hypergraph V} (hlin : H.IsLinear)
    (hloop : H.IsLoopless) {c : E(H) → C} (hc : IsMinimalProperEdgeColoring H c) {v : V}
    {c₀ : C} (hc₀ : c₀ ∉ cStarQuot H c ⟦v⟧) :
    (H.chromaticIndex : ℝ) + ((gammaSet H c v c₀).ncard : ℝ) ≤
      (((gammaSet H c v c₀).ncard : ℝ) + 1) / ((H.minRank : ℝ) - 1) *
        (H.twoSectionMaxDegree : ℝ) + 1 := by
  have hV : V(H).Finite := Set.toFinite V(H)
  have h413 := chromaticIndex_le_ncard_cStar_add_maxDegree_sub_one_mul_gamma_add_one hc hc₀
  have hcStar_le : (cStarQuot H c ⟦v⟧).ncard ≤ H.maxDegree :=
    IsProperEdgeColoring.ncard_cStarQuot_le_maxDegree hV hc.isProperEdgeColoring ⟦v⟧
  obtain ⟨e₀, _⟩ := hc.surjective c₀
  obtain ⟨x₀, hx₀⟩ := (hloop.nontrivial_of_mem e₀.2).nonempty
  have hmax_pos : 1 ≤ H.maxDegree := by
    have hdeg_pos : 1 ≤ H.degree x₀ :=
      (Set.ncard_pos (H.finite_incEdges hV x₀)).mpr ⟨e₀.1, mem_incEdges_iff.mpr ⟨e₀.2, hx₀⟩⟩
    exact hdeg_pos.trans (H.degree_le_maxDegree hV (H.mem_vertexSet_of_mem_edgeSet e₀.2 hx₀))
  have hnat : H.chromaticIndex + (gammaSet H c v c₀).ncard ≤
      ((gammaSet H c v c₀).ncard + 1) * H.maxDegree + 1 := by
    have hmul : (H.maxDegree - 1) * (gammaSet H c v c₀).ncard + (gammaSet H c v c₀).ncard =
        H.maxDegree * (gammaSet H c v c₀).ncard :=
      calc (H.maxDegree - 1) * (gammaSet H c v c₀).ncard + (gammaSet H c v c₀).ncard
          = ((H.maxDegree - 1) + 1) * (gammaSet H c v c₀).ncard := by ring
        _ = H.maxDegree * (gammaSet H c v c₀).ncard := by rw [Nat.sub_add_cancel hmax_pos]
    have hcomm : ((gammaSet H c v c₀).ncard + 1) * H.maxDegree =
        H.maxDegree + H.maxDegree * (gammaSet H c v c₀).ncard := by ring
    omega
  have har : 2 ≤ H.minRank := two_le_minRank_of_notMem_cStarQuot hloop hc c₀
  have hts : (H.minRank - 1) * H.maxDegree ≤ H.twoSectionMaxDegree :=
    hlin.minRank_sub_one_mul_maxDegree_le_twoSectionMaxDegree hV
  have hnat_mul : (H.minRank - 1) * (H.chromaticIndex + (gammaSet H c v c₀).ncard) ≤
      ((gammaSet H c v c₀).ncard + 1) * H.twoSectionMaxDegree + (H.minRank - 1) :=
    calc (H.minRank - 1) * (H.chromaticIndex + (gammaSet H c v c₀).ncard)
        ≤ (H.minRank - 1) * (((gammaSet H c v c₀).ncard + 1) * H.maxDegree + 1) :=
          Nat.mul_le_mul_left _ hnat
      _ = ((gammaSet H c v c₀).ncard + 1) * ((H.minRank - 1) * H.maxDegree) + (H.minRank - 1) := by
          ring
      _ ≤ ((gammaSet H c v c₀).ncard + 1) * H.twoSectionMaxDegree + (H.minRank - 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hts) _
  have hreal_mul : (((H.minRank : ℝ) - 1) *
      ((H.chromaticIndex : ℝ) + ((gammaSet H c v c₀).ncard : ℝ))) ≤
      (((gammaSet H c v c₀).ncard : ℝ) + 1) * (H.twoSectionMaxDegree : ℝ) +
        ((H.minRank : ℝ) - 1) := by
    have hcast : ((H.minRank - 1 : ℕ) : ℝ) = (H.minRank : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast]; exact_mod_cast hnat_mul
  have har_pos : (0 : ℝ) < (H.minRank : ℝ) - 1 := by
    have har_r : (2 : ℝ) ≤ (H.minRank : ℝ) := by exact_mod_cast har
    linarith
  have hdiv : (((gammaSet H c v c₀).ncard : ℝ) + 1) / ((H.minRank : ℝ) - 1) *
      (H.twoSectionMaxDegree : ℝ) + 1 =
      ((((gammaSet H c v c₀).ncard : ℝ) + 1) * (H.twoSectionMaxDegree : ℝ) +
        ((H.minRank : ℝ) - 1)) / ((H.minRank : ℝ) - 1) := by field_simp [har_pos.ne']
  rw [hdiv, le_div_iff₀ har_pos]; linarith

/-- **Sufficient condition via `gammaSet` cardinality.** If a finite linear loopless hypergraph `H`
with minimal proper edge coloring `c` possesses a missing color `c₀ ∉ cStarQuot H c ⟦v⟧` satisfying
`(gammaSet H c v c₀).ncard + 1 ≤ H.minRank - 1`, then
`H.chromaticIndex ≤ H.twoSectionMaxDegree + 1`. -/
theorem chromaticIndex_le_twoSectionMaxDegree_add_one_of_ncard_gamma_le [Finite V]
    {H : Hypergraph V} (hlin : H.IsLinear) (hloop : H.IsLoopless) {c : E(H) → C}
    (hc : IsMinimalProperEdgeColoring H c) {v : V}
    (hex : ∃ c₀ ∉ cStarQuot H c ⟦v⟧, (gammaSet H c v c₀).ncard + 1 ≤ H.minRank - 1) :
    H.chromaticIndex ≤ H.twoSectionMaxDegree + 1 := by
  obtain ⟨c₀, hc₀, hle⟩ := hex
  have hthm2 := chromaticIndex_add_ncard_gamma_le hlin hloop hc hc₀
  have har_pos : (0 : ℝ) < (H.minRank : ℝ) - 1 := by
    have har_r : (2 : ℝ) ≤ (H.minRank : ℝ) := by exact_mod_cast (show 2 ≤ H.minRank by omega)
    linarith
  have hrat_le : (((gammaSet H c v c₀).ncard : ℝ) + 1) / ((H.minRank : ℝ) - 1) ≤ 1 := by
    rw [div_le_one har_pos]
    have hle_r : (((gammaSet H c v c₀).ncard + 1 : ℕ) : ℝ) ≤ ((H.minRank - 1 : ℕ) : ℝ) := by
      exact_mod_cast hle
    rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one] at hle_r
  have hmul_le : (((gammaSet H c v c₀).ncard : ℝ) + 1) / ((H.minRank : ℝ) - 1) *
      (H.twoSectionMaxDegree : ℝ) ≤ (H.twoSectionMaxDegree : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) H.twoSectionMaxDegree]
  have hχ_real : (H.chromaticIndex : ℝ) ≤ ((H.twoSectionMaxDegree + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) (gammaSet H c v c₀).ncard]
  exact_mod_cast hχ_real

end GammaAndDerivedColor

/-! ### 5. Derived Hypergraph `derivedHellyHypergraph`, Helly Condition, and Clique Bound -/

section HellyAndClique

variable {V C : Type*}

/-- The derived hypergraph $H_\Gamma$ on `ThetaQuot H c v`, with vertex set
`⋃ c₀ ∈ (Set.univ \ cStarQuot H c ⟦v⟧), gammaSet H c v c₀` and hyperedges
`(gammaSet H c v) '' (Set.univ \ cStarQuot H c ⟦v⟧)`. -/
def derivedHellyHypergraph (H : Hypergraph V) (c : E(H) → C) (v : V) :
    Hypergraph (ThetaQuot H c v) where
  vertexSet := ⋃ c₀ ∈ (Set.univ \ cStarQuot H c ⟦v⟧), gammaSet H c v c₀
  edgeSet := (gammaSet H c v) '' (Set.univ \ cStarQuot H c ⟦v⟧)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨c₀, hc₀, rfl⟩; exact Set.subset_biUnion_of_mem hc₀

@[simp] theorem derivedHellyHypergraph_vertexSet (H : Hypergraph V) (c : E(H) → C) (v : V) :
    V(derivedHellyHypergraph H c v) =
      ⋃ c₀ ∈ (Set.univ \ cStarQuot H c ⟦v⟧), gammaSet H c v c₀ := rfl

@[simp] theorem derivedHellyHypergraph_edgeSet (H : Hypergraph V) (c : E(H) → C) (v : V) :
    E(derivedHellyHypergraph H c v) = (gammaSet H c v) '' (Set.univ \ cStarQuot H c ⟦v⟧) := rfl

private lemma nontrivial_of_two_le_ncard {α : Type*} {s : Set α} (h : 2 ≤ s.ncard) :
    s.Nontrivial := by
  have hfin : s.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have _ : Finite s := hfin.to_subtype
  exact Set.one_lt_ncard_iff_nontrivial.mp (by omega)

/-- When at least two colors lie outside `cStarQuot H c ⟦v⟧` under a minimal proper edge coloring
`c` on a finite vertex type `V`, any two hyperedges in `E(derivedHellyHypergraph H c v)` have
nonempty intersection. -/
theorem pairwise_inter_nonempty_derivedHellyHypergraph [Finite V] {H : Hypergraph V}
    {c : E(H) → C} (hc : IsMinimalProperEdgeColoring H c) {v : V}
    (hcard : 2 ≤ (Set.univ \ cStarQuot H c ⟦v⟧).ncard)
    {s₁ s₂ : Set (ThetaQuot H c v)} (hs₁ : s₁ ∈ E(derivedHellyHypergraph H c v))
    (hs₂ : s₂ ∈ E(derivedHellyHypergraph H c v)) :
    (s₁ ∩ s₂).Nonempty := by
  rcases hs₁ with ⟨c₁, hc₁, rfl⟩; rcases hs₂ with ⟨c₂, hc₂, rfl⟩
  by_cases hne : c₂ = c₁
  · subst hne
    obtain ⟨c', hc', hc'_ne⟩ := (nontrivial_of_two_le_ncard hcard).exists_ne c₂
    obtain ⟨u, hu, _, hsub⟩ := exists_thetaQuot_pair_subset_cStarTheta hc hc'_ne hc'.2
    exact ⟨⟦⟨⟦u⟧, hu⟩⟧, ⟨c', hc'.2, hc'_ne, hsub⟩, ⟨c', hc'.2, hc'_ne, hsub⟩⟩
  · obtain ⟨u, hu, _, hsub⟩ := exists_thetaQuot_pair_subset_cStarTheta hc hne hc₂.2
    have hsub' : ({c₂, c₁} : Set C) ⊆ cStarTheta H c v ⟦⟨⟦u⟧, hu⟩⟧ := by rwa [Set.pair_comm]
    exact ⟨⟦⟨⟦u⟧, hu⟩⟧, ⟨c₂, hc₂.2, hne, hsub⟩, ⟨c₁, hc₁.2, Ne.symm hne, hsub'⟩⟩

/-- If at least two colors lie outside `cStarQuot H c ⟦v⟧` and some vertex `u : V` has all missing
colors in `cStar H c u`, then `derivedHellyHypergraph H c v` has the Helly property. -/
theorem isHelly_derivedHellyHypergraph_of_subset_cStar {H : Hypergraph V} {c : E(H) → C} {v : V}
    (hcard : 2 ≤ (Set.univ \ cStarQuot H c ⟦v⟧).ncard)
    (hsub : ∃ u : V, Set.univ \ cStarQuot H c ⟦v⟧ ⊆ cStar H c u) :
    (derivedHellyHypergraph H c v).IsHelly := by
  obtain ⟨u, hu_sub⟩ := hsub
  have hnt : (Set.univ \ cStarQuot H c ⟦v⟧).Nontrivial := nontrivial_of_two_le_ncard hcard
  obtain ⟨col₀, hcol₀⟩ := hnt.nonempty
  have hu_om : (⟦u⟧ : IncQuot H) ∈ omegaSet H c v := ⟨col₀, hu_sub hcol₀, hcol₀.2⟩
  refine isHelly_of_common_vertex ⟨⟦⟨⟦u⟧, hu_om⟩⟧, ?_⟩
  rintro _ ⟨c₀, hc₀, rfl⟩
  obtain ⟨c₁, hc₁, hc₁_ne⟩ := hnt.exists_ne c₀
  refine ⟨c₁, hc₁.2, hc₁_ne, ?_⟩
  rw [cStarTheta_mk, cStarQuot_mk]
  rintro col (rfl | rfl) <;> [exact hu_sub hc₀; exact hu_sub hc₁]

private lemma natCard_le_twoSectionMaxDegree_of_subset_cStar [Finite V] [Finite C]
    {H : Hypergraph V} (hlin : H.IsLinear) (har : 3 ≤ H.minRank) {c : E(H) → C}
    (hc : H.IsProperEdgeColoring c) {v u : V}
    (hu_sub : Set.univ \ cStarQuot H c ⟦v⟧ ⊆ cStar H c u) :
    Nat.card C ≤ H.twoSectionMaxDegree := by
  have hV : V(H).Finite := Set.toFinite V(H)
  have huniv : cStarQuot H c ⟦v⟧ ∪ (Set.univ \ cStarQuot H c ⟦v⟧) = Set.univ := by ext x; simp
  have hcompl_le : (Set.univ \ cStarQuot H c ⟦v⟧).ncard ≤ H.maxDegree :=
    (Set.ncard_le_ncard hu_sub (Set.toFinite _)).trans
      (IsProperEdgeColoring.ncard_cStar_le_maxDegree hV hc u)
  have hcard_le : Nat.card C ≤ 2 * H.maxDegree :=
    calc Nat.card C
        = (Set.univ : Set C).ncard := by rw [Set.ncard_univ]
      _ = (cStarQuot H c ⟦v⟧ ∪ (Set.univ \ cStarQuot H c ⟦v⟧)).ncard := by rw [huniv]
      _ ≤ (cStarQuot H c ⟦v⟧).ncard + (Set.univ \ cStarQuot H c ⟦v⟧).ncard :=
          Set.ncard_union_le _ _
      _ ≤ H.maxDegree + H.maxDegree :=
          Nat.add_le_add (IsProperEdgeColoring.ncard_cStarQuot_le_maxDegree hV hc ⟦v⟧) hcompl_le
      _ = 2 * H.maxDegree := (two_mul H.maxDegree).symm
  exact hcard_le.trans <|
    (Nat.mul_le_mul_right H.maxDegree (show 2 ≤ H.minRank - 1 by omega)).trans
      (hlin.minRank_sub_one_mul_maxDegree_le_twoSectionMaxDegree hV)

/-- **Helly Sufficient Condition for the Berge--Füredi Bound.** Let `H` be a finite linear loopless
hypergraph with antirank `3 ≤ H.minRank` and `c : E(H) → C` a minimal proper edge coloring. If for
some vertex `v : V` the derived hypergraph `derivedHellyHypergraph H c v` has the Helly property,
then `H.chromaticIndex ≤ H.twoSectionMaxDegree + 1`. -/
theorem chromaticIndex_le_twoSectionMaxDegree_add_one_of_isHelly_derivedHelly [Finite V]
    {H : Hypergraph V} (hlin : H.IsLinear) (hloop : H.IsLoopless) (har : 3 ≤ H.minRank)
    {c : E(H) → C} (hc : IsMinimalProperEdgeColoring H c) {v : V}
    (hHelly : (derivedHellyHypergraph H c v).IsHelly) :
    H.chromaticIndex ≤ H.twoSectionMaxDegree + 1 := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have _ : Finite C := finite_color_of_isMinimalProperEdgeColoring hE hc
  by_cases hle1 : (Set.univ \ cStarQuot H c ⟦v⟧).ncard ≤ 1
  · exact (chromaticIndex_le_twoSectionMaxDegree_add_one_of_ncard_compl_le_one
      hlin hloop hc hle1).2
  · have h2 : 2 ≤ (Set.univ \ cStarQuot H c ⟦v⟧).ncard := by omega
    have hE_fin : E(derivedHellyHypergraph H c v).Finite :=
      (Set.toFinite (Set.univ \ cStarQuot H c ⟦v⟧)).image (gammaSet H c v)
    let ℱ : Finset (Set (ThetaQuot H c v)) := hE_fin.toFinset
    obtain ⟨c₀, hc₀⟩ := (nontrivial_of_two_le_ncard h2).nonempty
    have hℱ_sub : (ℱ : Set (Set (ThetaQuot H c v))) ⊆ E(derivedHellyHypergraph H c v) :=
      fun _ hs ↦ hE_fin.mem_toFinset.mp hs
    obtain ⟨z, hz⟩ := hHelly ℱ ⟨gammaSet H c v c₀, hE_fin.mem_toFinset.mpr ⟨c₀, hc₀, rfl⟩⟩ hℱ_sub
      fun _ hs₁ _ hs₂ ↦
        pairwise_inter_nonempty_derivedHellyHypergraph hc h2 (hℱ_sub hs₁) (hℱ_sub hs₂)
    obtain ⟨⟨q, hq⟩, rfl⟩ := Quotient.exists_rep z
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    have hu_sub : Set.univ \ cStarQuot H c ⟦v⟧ ⊆ cStar H c u := fun col hcol ↦ by
      have hmemγ : (⟦⟨⟦u⟧, hq⟩⟧ : ThetaQuot H c v) ∈ gammaSet H c v col :=
        Set.mem_iInter₂.mp hz (gammaSet H c v col) (hE_fin.mem_toFinset.mpr ⟨col, hcol, rfl⟩)
      exact (mem_gammaSet_iff.mp hmemγ).choose_spec.2.2 (Set.mem_insert col _)
    rw [← hc.natCard_eq]
    exact (natCard_le_twoSectionMaxDegree_of_subset_cStar hlin har hc.isProperEdgeColoring
      hu_sub).trans (Nat.le_succ _)

/-- **Proper-Coloring Uniform Clique Bound.** In a `k`-uniform linear hypergraph `H` (`3 ≤ k`) on a
finite vertex type `V` with a proper edge coloring `c : E(H) → C` into a finite color palette `C`,
if for some `v : V` there is a pairwise-intersecting hyperedge family `ℱ : Set E(H)` with
`k ^ 2 - k + 1 < ℱ.ncard` whose color image `c '' ℱ` equals `Set.univ \ cStarQuot H c ⟦v⟧`, then
`Nat.card C ≤ H.twoSectionMaxDegree + 1` (in fact `Nat.card C ≤ H.twoSectionMaxDegree`). -/
theorem natCard_le_twoSectionMaxDegree_add_one_of_clique_gt [Finite V] [Finite C] {k : ℕ}
    {H : Hypergraph V} (hunif : H.IsUniform k) (hlin : H.IsLinear) (hk : 3 ≤ k)
    {c : E(H) → C} (hc : H.IsProperEdgeColoring c) {v : V} {ℱ : Set E(H)}
    (hclique : ∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, ((e₁ : Set V) ∩ (e₂ : Set V)).Nonempty)
    (himg : c '' ℱ = Set.univ \ cStarQuot H c ⟦v⟧) (hcard : k ^ 2 - k + 1 < ℱ.ncard) :
    Nat.card C ≤ H.twoSectionMaxDegree + 1 := by
  have _ : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).to_subtype
  let ℱ₀ : Set (Set V) := Subtype.val '' ℱ
  have hℱ₀_sub : ℱ₀ ⊆ E(H) := by rintro _ ⟨e, _, rfl⟩; exact e.2
  have hℱ₀_card : k ^ 2 - k + 1 < ℱ₀.ncard := by
    rwa [Set.ncard_image_of_injective ℱ Subtype.val_injective]
  obtain ⟨u, _, hall⟩ :=
    hlin.exists_mem_forall_of_isUniform_of_pairwise_inter_nonempty hunif hℱ₀_sub
      ((Set.toFinite ℱ).image Subtype.val)
      (by rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩; exact hclique e₁ he₁ e₂ he₂) hℱ₀_card
  obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero (s := ℱ₀) (by omega)
  have har : 3 ≤ H.minRank := by rwa [hunif.minRank_eq ⟨e₀, hℱ₀_sub he₀⟩]
  have hu_sub : Set.univ \ cStarQuot H c ⟦v⟧ ⊆ cStar H c u := by
    rw [← himg]; rintro _ ⟨e, heℱ, rfl⟩; exact ⟨e, hall (e : Set V) ⟨e, heℱ, rfl⟩, rfl⟩
  exact (natCard_le_twoSectionMaxDegree_of_subset_cStar hlin har hc hu_sub).trans (Nat.le_succ _)

/-- **Uniform Clique Sufficient Condition for the Berge--Füredi Bound.** Let `H` be a `k`-uniform
linear hypergraph (`3 ≤ k`) on a finite vertex type `V` with a minimal proper edge coloring
`c : E(H) → C`. Suppose that for a vertex `v : V` (in particular for a vertex attaining
`H.twoSectionDegree v = H.twoSectionMaxDegree`), there exists a pairwise-intersecting hyperedge
family `ℱ : Set E(H)` satisfying `c '' ℱ = Set.univ \ cStarQuot H c ⟦v⟧` and
`k ^ 2 - k + 1 < ℱ.ncard` (which automatically forces `(Set.univ \ cStarQuot H c ⟦v⟧).Nonempty`).
Then `H.chromaticIndex ≤ H.twoSectionMaxDegree + 1`. -/
theorem chromaticIndex_le_twoSectionMaxDegree_add_one_of_clique_gt [Finite V] {k : ℕ}
    {H : Hypergraph V} (hunif : H.IsUniform k) (hlin : H.IsLinear) (hk : 3 ≤ k)
    {c : E(H) → C} (hc : IsMinimalProperEdgeColoring H c) {v : V} {ℱ : Set E(H)}
    (hclique : ∀ e₁ ∈ ℱ, ∀ e₂ ∈ ℱ, ((e₁ : Set V) ∩ (e₂ : Set V)).Nonempty)
    (himg : c '' ℱ = Set.univ \ cStarQuot H c ⟦v⟧) (hcard : k ^ 2 - k + 1 < ℱ.ncard) :
    H.chromaticIndex ≤ H.twoSectionMaxDegree + 1 := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have _ : Finite C := finite_color_of_isMinimalProperEdgeColoring hE hc
  rw [← hc.natCard_eq]
  exact natCard_le_twoSectionMaxDegree_add_one_of_clique_gt hunif hlin hk hc.isProperEdgeColoring
    hclique himg hcard

end HellyAndClique

end Papers.arxiv_2510_07494
