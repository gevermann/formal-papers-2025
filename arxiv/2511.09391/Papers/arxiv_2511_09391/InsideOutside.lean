module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Elvin, Hajrudin Fejzić, and
   Youngsu Kim, "On Wegner's 8-Coloring Theorem for Planar Graphs of Maximum Degree Three",
   arXiv:2511.09391v1 (wegner2025.tex), https://arxiv.org/abs/2511.09391.
   Original paper copyright (c) 2025 Gabriel Elvin, Hajrudin Fejzić, and Youngsu Kim, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Topology.JordanCurve.Enclosure
public import Papers.arxiv_2511_09391.Basic

import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycle
import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
import PaperLib.Topology.JordanCurve.ThetaCurve.Planar
import PaperLib.Topology.Path.Arc
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Topology.Path.Map

/-!
# The Inside-Outside Lemma, Planar Inversion, and Theta-Triad Separation

Jordan-curve decomposition of vertices relative to a cycle in a planar drawing, the
Inside-Outside Lemma for distance-2 colorings across short cycles in subcubic and cubic planar
graphs, planar inversion emptying the interior of a cycle with empty exterior, and a theta-triad
Jordan separation lemma from Elvin, Fejzić, and Kim (`arXiv:2511.09391v1`, `wegner2025.tex`).

## Main declarations

* `Papers.arxiv_2511_09391.cycleInsideVerts`, `Papers.arxiv_2511_09391.cycleOutsideVerts`,
  `Papers.arxiv_2511_09391.isJordanCurve_range_walkPath_of_isCycle`,
  `Papers.arxiv_2511_09391.mem_range_walkPath_vertex_iff_of_isCycle`,
  `Papers.arxiv_2511_09391.not_adj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts`:
  cycle Jordan curves and adjacency separation between interior and exterior vertices.
* `Papers.arxiv_2511_09391.not_distTwoAdj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts`,
  `Papers.arxiv_2511_09391.insideOutside_lemma_of_subcubic`,
  `Papers.arxiv_2511_09391.insideOutside_lemma`: Lemma 1 (Inside-Outside Lemma) gluing
  distance-2 `m`-colorings across a cycle of length at most `5`.
* `Papers.arxiv_2511_09391.exists_planarDrawing_empty_inside_of_empty_outside`,
  `Papers.arxiv_2511_09391.exists_planarDrawing_empty_inside_of_empty_or_empty`: Remark 1
  (planar inversion), producing a planar drawing with empty cycle interior.
* `Papers.arxiv_2511_09391.jordanSeparates_of_thetaPaths`,
  `Papers.arxiv_2511_09391.range_walkPath_append_reverse`: Jordan separation for three
  internally disjoint paths between two vertices in a planar drawing.

## Source correspondence

Corresponds to `wegner2025.tex` (`arXiv:2511.09391v1`, Section 2):
* Lemma 1 (`\label{io}`, lines 182–201):
  `not_distTwoAdj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts`,
  `insideOutside_lemma_of_subcubic`, `insideOutside_lemma`.
* Remark 1 (lines 224–228): `exists_planarDrawing_empty_inside_of_empty_outside`,
  `exists_planarDrawing_empty_inside_of_empty_or_empty`.
* Geometric separation helper for Section 2 cycle analysis: `jordanSeparates_of_thetaPaths`,
  `range_walkPath_append_reverse`.
-/

public section

namespace Papers.arxiv_2511_09391

open Complex Function Metric Set SimpleGraph TauCeti Topology
open scoped unitInterval

/-! ### 1. Cycle Jordan Curve and Inside/Outside Vertex Sets -/

section CycleVertices

/-- The set of vertices whose image under `ν` lies in the Jordan interior of the closed curve
traced by `c`. -/
noncomputable def cycleInsideVerts {V : Type*} {G : SimpleGraph V} (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) {u : V} (c : G.Walk u u) : Set V :=
  {v : V | ν v ∈ TauCeti.jordanInside (Set.range (SimpleGraph.walkPath γ c))}

/-- Explicit unfolding of `cycleInsideVerts`. -/
theorem cycleInsideVerts_def {V : Type*} {G : SimpleGraph V} (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) {u : V} (c : G.Walk u u) :
    cycleInsideVerts ν γ c =
      {v : V | ν v ∈ TauCeti.jordanInside (Set.range (SimpleGraph.walkPath γ c))} := by rfl

/-- Membership characterization for `cycleInsideVerts`. -/
@[simp, grind =] theorem mem_cycleInsideVerts_iff {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {u : V} {c : G.Walk u u} {v : V} :
    v ∈ cycleInsideVerts ν γ c ↔
      ν v ∈ TauCeti.jordanInside (Set.range (SimpleGraph.walkPath γ c)) := Iff.rfl

/-- The set of vertices whose image under `ν` lies in the Jordan exterior of the closed curve
traced by `c`. -/
noncomputable def cycleOutsideVerts {V : Type*} {G : SimpleGraph V} (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) {u : V} (c : G.Walk u u) : Set V :=
  {v : V | ν v ∈ TauCeti.jordanOutside (Set.range (SimpleGraph.walkPath γ c))}

/-- Explicit unfolding of `cycleOutsideVerts`. -/
theorem cycleOutsideVerts_def {V : Type*} {G : SimpleGraph V} (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) {u : V} (c : G.Walk u u) :
    cycleOutsideVerts ν γ c =
      {v : V | ν v ∈ TauCeti.jordanOutside (Set.range (SimpleGraph.walkPath γ c))} := by rfl

/-- Membership characterization for `cycleOutsideVerts`. -/
@[simp, grind =] theorem mem_cycleOutsideVerts_iff {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {u : V} {c : G.Walk u u} {v : V} :
    v ∈ cycleOutsideVerts ν γ c ↔
      ν v ∈ TauCeti.jordanOutside (Set.range (SimpleGraph.walkPath γ c)) := Iff.rfl

private lemma mem_edges_iff_getElem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (e : Sym2 V),
      e ∈ p.edges ↔
        ∃ (i : ℕ) (hi : i + 1 < p.support.length), e = s(p.support[i], p.support[i + 1])
  | _, _, .nil, e => by simp
  | a, _, .cons (v := b) h q, e => by
    rw [Walk.edges_cons, List.mem_cons, mem_edges_iff_getElem_support q e]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by rw [Walk.support_cons, List.length_cons, Walk.length_support]; omega, by simp⟩
      · exact ⟨i + 1, by rw [Walk.support_cons, List.length_cons]; omega, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl (by simp)
      | succ j =>
        exact Or.inr ⟨j, by rw [Walk.support_cons, List.length_cons] at hi; omega, by simp⟩

private lemma mem_dropLast_support_iff {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {x : V} : x ∈ c.support.dropLast ↔ x ∈ c.support := by
  have hne : c.support ≠ [] := Walk.support_ne_nil c
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hlast : c.support.getLast hne = u := Walk.getLast_support c
  have hsplit : c.support = c.support.dropLast ++ [u] :=
    (List.dropLast_append_getLast hne).symm.trans (congrArg (c.support.dropLast ++ [·]) hlast)
  have hu_mem : u ∈ c.support.dropLast := by
    have h0 : 0 < c.support.dropLast.length := by
      rw [List.length_dropLast, Walk.length_support]; omega
    exact List.mem_iff_getElem.mpr ⟨0, h0, by rw [List.getElem_dropLast h0]; simp⟩
  refine ⟨fun hx ↦ hsplit ▸ List.mem_append_left [u] hx, fun hx ↦ ?_⟩
  rw [hsplit, List.mem_append, List.mem_singleton] at hx
  exact hx.elim id fun hxu ↦ hxu ▸ hu_mem

private lemma mem_edges_iff_mem_cycleEdgeSet_dropLast {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (e : Sym2 V) :
    e ∈ c.edges ↔ e ∈ ChenYuPlanar.cycleEdgeSet c.support.dropLast := by
  have hlen : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, Walk.length_support]; omega
  have hlen_sup : c.support.length = c.length + 1 := Walk.length_support c
  have h3 : 3 ≤ c.length := hc.three_le_length
  have h0 : c.support[0]'(by omega) = u := by simp
  have hlast : c.support[c.length]'(by omega) = u := by
    have h1 := Walk.getLast_support c
    rw [List.getLast_eq_getElem] at h1
    have hidx : c.support.length - 1 = c.length := by omega
    simpa only [hidx] using h1
  rw [mem_edges_iff_getElem_support c e]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by omega, ?_⟩
    rw [List.getElem_dropLast (by omega)]
    by_cases hlt : i + 1 < c.support.dropLast.length
    · simp only [Nat.mod_eq_of_lt hlt, List.getElem_dropLast hlt]
    · have hi_eq : i + 1 = c.length := by omega
      have hmod : (i + 1) % c.support.dropLast.length = 0 := by rw [hlen, hi_eq, Nat.mod_self]
      simp only [hmod, List.getElem_dropLast (by omega : 0 < c.support.dropLast.length), h0]
      have hval : c.support[i + 1] = u := by simpa only [hi_eq] using hlast
      rw [hval]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by omega, ?_⟩
    rw [List.getElem_dropLast hi]
    by_cases hlt : i + 1 < c.support.dropLast.length
    · simp only [Nat.mod_eq_of_lt hlt, List.getElem_dropLast hlt]
    · have hi_eq : i + 1 = c.length := by omega
      have hmod : (i + 1) % c.support.dropLast.length = 0 := by rw [hlen, hi_eq, Nat.mod_self]
      simp only [hmod, List.getElem_dropLast (by omega : 0 < c.support.dropLast.length), h0]
      have hval : c.support[i + 1] = u := by simpa only [hi_eq] using hlast
      rw [hval]

private lemma range_walkPath_eq_cycleCurve {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    Set.range (SimpleGraph.walkPath γ c) = ChenYuPlanar.cycleCurve ν γ c.support.dropLast := by
  have hC := ChenYuPlanar.IsSimpleCycle.of_isCycle hc
  ext z
  rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD c, ChenYuPlanar.mem_cycleCurve_iff]
  refine ⟨?_, fun ⟨a, b, hab, he, hz⟩ ↦
    Or.inr ⟨a, b, hab, (mem_edges_iff_mem_cycleEdgeSet_dropLast hc _).mpr he, hz⟩⟩
  rintro (rfl | ⟨a, b, hab, he, hz⟩)
  · exact ChenYuPlanar.mem_cycleCurve_iff.mp
      (hC.vertex_mem_cycleCurve ((mem_dropLast_support_iff hc).mpr c.start_mem_support))
  · exact ⟨a, b, hab, (mem_edges_iff_mem_cycleEdgeSet_dropLast hc _).mp he, hz⟩

/-- The trace of a cycle walk in a planar drawing is a Jordan curve in `ℂ`. -/
theorem isJordanCurve_range_walkPath_of_isCycle {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    TauCeti.IsJordanCurve (Set.range (SimpleGraph.walkPath γ c)) := by
  rw [range_walkPath_eq_cycleCurve hD hc]
  exact ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD
    (ChenYuPlanar.IsSimpleCycle.of_isCycle hc)

/-- A vertex image `ν v` lies on the trace of a cycle `c` iff `v` belongs to `c.support`. -/
theorem mem_range_walkPath_vertex_iff_of_isCycle {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (v : V) :
    ν v ∈ Set.range (SimpleGraph.walkPath γ c) ↔ v ∈ c.support := by
  rw [range_walkPath_eq_cycleCurve hD hc,
    ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hD
      (ChenYuPlanar.IsSimpleCycle.of_isCycle hc),
    mem_dropLast_support_iff hc]

/-- No edge in a planar drawing joins a vertex inside a cycle to a vertex outside the cycle. -/
theorem not_adj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts {V : Type*} {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {u : V} {c : G.Walk u u} (hc : c.IsCycle) {v w : V}
    (hv : v ∈ cycleInsideVerts ν γ c) (hw : w ∈ cycleOutsideVerts ν γ c) : ¬ G.Adj v w := by
  intro hvw
  set J := Set.range (SimpleGraph.walkPath γ c)
  have hJ : IsJordanCurve J := isJordanCurve_range_walkPath_of_isCycle hD hc
  have hv_not : ν v ∉ J := (mem_jordanInside_iff.mp hv).2
  have hw_not : ν w ∉ J := fun h ↦ mem_jordanOutside_iff.mp hw (TauCeti.subset_filledHull h)
  have hv_sup : v ∉ c.support := by rwa [← mem_range_walkPath_vertex_iff_of_isCycle hD hc]
  have he_not : s(v, w) ∉ ChenYuPlanar.cycleEdgeSet c.support.dropLast := fun he ↦
    hv_sup ((mem_dropLast_support_iff hc).mp (ChenYuPlanar.mem_of_mem_cycleEdgeSet he).1)
  have hdisj : Disjoint (γ hvw '' Ioo (0 : I) 1) J := by
    simpa only [J, range_walkPath_eq_cycleCurve hD hc] using
      ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hD hvw he_not
  have hjoined : JoinedIn Jᶜ (ν v) (ν w) := ⟨γ hvw, fun t ↦ by
    by_cases ht0 : t = 0
    · simpa [ht0] using hv_not
    · by_cases ht1 : t = 1
      · simpa [ht1] using hw_not
      · exact Set.disjoint_left.mp hdisj
          ⟨t, ⟨lt_of_le_of_ne t.2.1 (fun h ↦ ht0 h.symm),
               lt_of_le_of_ne t.2.2 (fun h ↦ ht1 h)⟩, rfl⟩⟩
  exact (hJ.jordanSeparates_iff_not_joinedIn_compl hv_not hw_not).mp
    (jordanSeparates_iff.mpr (Or.inl ⟨hv, hw⟩)) hjoined

end CycleVertices

/-! ### 2. Lemma 1: The Inside-Outside Lemma -/

section InsideOutsideLemma

private lemma exists_two_cycle_neighbors {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    ∃ a b : V, a ∈ c.support ∧ b ∈ c.support ∧ a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
  have hC := ChenYuPlanar.IsSimpleCycle.of_isCycle hc
  set C := c.support.dropLast
  have hL : 3 ≤ C.length := hC.2.1
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((mem_dropLast_support_iff hc).mpr hx)
  have hi' : i < C.length := hi
  let j₁ : ℕ := (i + 1) % C.length
  let j₂ : ℕ := (i + C.length - 1) % C.length
  have hj₁ : j₁ < C.length := Nat.mod_lt _ (by omega)
  have hj₂ : j₂ < C.length := Nat.mod_lt _ (by omega)
  have hne_idx : j₁ ≠ j₂ := fun h1 ↦ by
    change (i + 1) % C.length = (i + C.length - 1) % C.length at h1
    by_cases hi0 : i = 0
    · subst hi0
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    · by_cases hi1 : i + 1 < C.length
      · rw [show i + C.length - 1 = (i - 1) + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · have hi_eq : i = C.length - 1 := by omega
        subst hi_eq
        rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self,
          show C.length - 1 + C.length - 1 = (C.length - 2) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hstep : (j₂ + 1) % C.length = i := by
    rw [show (j₂ + 1) % C.length = (i + C.length - 1 + 1) % C.length by simp [j₂, Nat.add_mod],
      show i + C.length - 1 + 1 = i + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi']
  refine ⟨C[j₁], C[j₂], (mem_dropLast_support_iff hc).mp (List.getElem_mem hj₁),
    (mem_dropLast_support_iff hc).mp (List.getElem_mem hj₂),
    fun h ↦ hne_idx ((List.Nodup.getElem_inj_iff hC.1).mp h), hC.2.2 i hi, ?_⟩
  have hCeq : C[(j₂ + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[i] := by congr 1
  exact (hCeq ▸ hC.2.2 j₂ hj₂).symm

/-- In a finite subcubic planar graph, no vertex inside a cycle is distance-2 adjacent to any
vertex outside the cycle. -/
theorem not_distTwoAdj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {v w : V} (hv : v ∈ cycleInsideVerts ν γ c)
    (hw : w ∈ cycleOutsideVerts ν γ c) : ¬ DistTwoAdj G v w := by
  classical
  intro hdist
  rw [distTwoAdj_iff, adjSecondOrder_iff] at hdist
  rcases hdist with hvw | ⟨hvw_ne, x, hvx, hxw⟩
  · exact not_adj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts hD hc hv hw hvw
  · set J := Set.range (SimpleGraph.walkPath γ c)
    have hxJ : ν x ∈ J := by
      have huniv : ν x ∈ jordanInside J ∪ J ∪ jordanOutside J := by
        rw [jordanInside_union_self_union_jordanOutside]; trivial
      rcases huniv with (h | h) | h
      · exact (not_adj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts hD hc h hw hxw).elim
      · exact h
      · exact (not_adj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts hD hc hv h hvx).elim
    obtain ⟨a, b, ha, hb, hab, hxa, hxb⟩ :=
      exists_two_cycle_neighbors hc ((mem_range_walkPath_vertex_iff_of_isCycle hD hc x).mp hxJ)
    have hv_not : v ∉ c.support := by
      rw [← mem_range_walkPath_vertex_iff_of_isCycle hD hc]; exact (mem_jordanInside_iff.mp hv).2
    have hw_not : w ∉ c.support := by
      rw [← mem_range_walkPath_vertex_iff_of_isCycle hD hc]
      exact fun h ↦ mem_jordanOutside_iff.mp hw (TauCeti.subset_filledHull h)
    have hsub : ({a, b, v, w} : Finset V) ⊆ (Set.toFinite (G.neighborSet x)).toFinset := by
      intro y hy
      rw [Set.Finite.mem_toFinset, mem_neighborSet]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hxa
      · exact hxb
      · exact hvx.symm
      · exact hxw
    have hcard4 : ({a, b, v, w} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hvw_ne]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hv_not (h ▸ hb), fun h ↦ hw_not (h ▸ hb)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hab, fun h ↦ hv_not (h ▸ ha), fun h ↦ hw_not (h ▸ ha)⟩
    have hle := Finset.card_le_card hsub
    rw [hcard4, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset] at hle
    have hdegx := hdeg x; omega

private lemma distTwoAdj_induce_of_mem_cycle_le_five {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hlen : c.length ≤ 5) {S : Set V}
    (hS : {v : V | v ∈ c.support} ⊆ S) {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support)
    (hxy : x ≠ y) : DistTwoAdj (G.induce S) ⟨x, hS hx⟩ ⟨y, hS hy⟩ := by
  have hC := ChenYuPlanar.IsSimpleCycle.of_isCycle hc
  set C := c.support.dropLast
  have hL_eq : C.length = c.length := by rw [List.length_dropLast, Walk.length_support]; omega
  have hL3 : 3 ≤ C.length := hC.2.1
  have hL5 : C.length ≤ 5 := hL_eq ▸ hlen
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((mem_dropLast_support_iff hc).mpr hx)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((mem_dropLast_support_iff hc).mpr hy)
  have hi' : i < C.length := hi
  have hj' : j < C.length := hj
  have hij : i ≠ j := fun h ↦ hxy (by subst h; rfl)
  let d : ℕ := (j + C.length - i) % C.length
  have hd_lt : d < C.length := Nat.mod_lt _ (by omega)
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : (j + C.length - i) % C.length = 0 := by omega
    by_cases hji : i ≤ j
    · rw [show j + C.length - i = (j - i) + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hd_eq; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hd_eq; omega
  have hshift : (i + d) % C.length = j := by
    rw [show (i + d) % C.length = (i + (j + C.length - i)) % C.length by simp [d, Nat.add_mod],
      show i + (j + C.length - i) = j + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
  have hsub_C : ∀ k (hk : k < C.length), C[k] ∈ S := fun k hk ↦
    hS ((mem_dropLast_support_iff hc).mp (List.getElem_mem hk))
  rw [distTwoAdj_iff, adjSecondOrder_iff]
  by_cases hd1 : d = 1
  · left; change G.Adj C[i] C[j]
    have hidx : (i + 1) % C.length = j := hd1 ▸ hshift
    simpa only [hidx] using hC.2.2 i hi'
  · by_cases hd_last : d = C.length - 1
    · left; change G.Adj C[i] C[j]
      have hidx : (j + 1) % C.length = i := by
        have h1 : (i + (C.length - 1)) % C.length = j := hd_last ▸ hshift
        rw [← h1, Nat.mod_add_mod, show i + (C.length - 1) + 1 = i + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi']
      exact (by simpa only [hidx] using hC.2.2 j hj' : G.Adj C[j] C[i]).symm
    · by_cases hd2 : d = 2
      · right
        have hk : (i + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        refine ⟨fun h ↦ hxy (congrArg Subtype.val h), ⟨C[(i + 1) % C.length]'hk, hsub_C _ hk⟩,
          hC.2.2 i hi', ?_⟩
        change G.Adj (C[(i + 1) % C.length]'hk) C[j]
        have hidx : ((i + 1) % C.length + 1) % C.length = j := by
          rw [Nat.mod_add_mod, show i + 1 + 1 = i + 2 by omega]; exact hd2 ▸ hshift
        simpa only [hidx] using hC.2.2 ((i + 1) % C.length) hk
      · have hd3 : d = C.length - 2 := by omega
        right
        have hk : (j + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        refine ⟨fun h ↦ hxy (congrArg Subtype.val h), ⟨C[(j + 1) % C.length]'hk, hsub_C _ hk⟩,
          ?_, (hC.2.2 j hj').symm⟩
        change G.Adj C[i] (C[(j + 1) % C.length]'hk)
        have hidx : ((j + 1) % C.length + 1) % C.length = i := by
          have h1 : (i + (C.length - 2)) % C.length = j := hd3 ▸ hshift
          rw [Nat.mod_add_mod, add_assoc, ← h1, Nat.mod_add_mod,
            show i + (C.length - 2) + (1 + 1) = i + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi']
        have hadj := hC.2.2 ((j + 1) % C.length) hk
        simpa only [hidx] using hadj.symm

private lemma exists_perm_comp_eq {α : Type*} [Finite α] {m : ℕ} {g₀ g₁ : α → Fin m}
    (hg₀ : Injective g₀) (hg₁ : Injective g₁) :
    ∃ π : Equiv.Perm (Fin m), ∀ a : α, π (g₁ a) = g₀ a := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let A : Finset (Fin m) := Finset.univ.image g₁
  let B : Finset (Fin m) := Finset.univ.image g₀
  let e₁ : α ≃ {k : Fin m // k ∈ A} :=
    Equiv.ofBijective (fun a ↦ ⟨g₁ a, Finset.mem_image_of_mem g₁ (Finset.mem_univ a)⟩)
      ⟨fun a b h ↦ hg₁ (congrArg Subtype.val h), fun ⟨k, hk⟩ ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk; exact ⟨a, rfl⟩⟩
  let e₀ : α ≃ {k : Fin m // k ∈ B} :=
    Equiv.ofBijective (fun a ↦ ⟨g₀ a, Finset.mem_image_of_mem g₀ (Finset.mem_univ a)⟩)
      ⟨fun a b h ↦ hg₀ (congrArg Subtype.val h), fun ⟨k, hk⟩ ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk; exact ⟨a, rfl⟩⟩
  have hcard : Fintype.card {k : Fin m // k ∉ A} = Fintype.card {k : Fin m // k ∉ B} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      Finset.card_image_of_injective _ hg₁, Finset.card_image_of_injective _ hg₀]
  let π : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans
      (((e₁.symm.trans e₀).sumCongr (Fintype.equivOfCardEq hcard)).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨π, fun a ↦ ?_⟩
  have hmem : g₁ a ∈ A := Finset.mem_image_of_mem g₁ (Finset.mem_univ a)
  have hsymm : (Equiv.sumCompl (· ∈ A)).symm (g₁ a) = Sum.inl ⟨g₁ a, hmem⟩ :=
    (Equiv.sumCompl (· ∈ A)).symm_apply_eq.mpr rfl
  change (Equiv.sumCompl (· ∈ B))
    (((e₁.symm.trans e₀).sumCongr (Fintype.equivOfCardEq hcard))
      ((Equiv.sumCompl (· ∈ A)).symm (g₁ a))) = g₀ a
  rw [hsymm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  change (e₀ (e₁.symm ⟨g₁ a, hmem⟩)).1 = g₀ a
  rw [show e₁.symm ⟨g₁ a, hmem⟩ = a from e₁.symm_apply_apply a]
  rfl

/-- Inside-Outside Lemma for finite subcubic planar graphs: if a cycle `c` has length at most `5`
and the subgraphs induced by `c` together with its interior vertices and by `c` together with its
exterior vertices are both distance-2 `m`-colorable, then `G` is distance-2 `m`-colorable. -/
theorem insideOutside_lemma_of_subcubic {V : Type*} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hlen : c.length ≤ 5) {m : ℕ}
    (hH₀ : IsDistTwoColorable (G.induce ({v : V | v ∈ c.support} ∪ cycleInsideVerts ν γ c)) m)
    (hH₁ : IsDistTwoColorable (G.induce ({v : V | v ∈ c.support} ∪ cycleOutsideVerts ν γ c)) m) :
    IsDistTwoColorable G m := by
  classical
  set S₀ : Set V := {v : V | v ∈ c.support} ∪ cycleInsideVerts ν γ c
  set S₁ : Set V := {v : V | v ∈ c.support} ∪ cycleOutsideVerts ν γ c
  set J := Set.range (SimpleGraph.walkPath γ c)
  obtain ⟨f₀, hf₀⟩ := isDistTwoColorable_iff.mp hH₀
  obtain ⟨f₁, hf₁⟩ := isDistTwoColorable_iff.mp hH₁
  rw [isDistTwoColoring_iff] at hf₀ hf₁
  have hg₀ : Injective (fun v : {v : V // v ∈ c.support} ↦ f₀ ⟨v.1, Or.inl v.2⟩) := fun v w h ↦
    by_contra fun hne ↦ hf₀ (distTwoAdj_induce_of_mem_cycle_le_five hc hlen subset_union_left
      v.2 w.2 (fun h' ↦ hne (Subtype.ext h'))) h
  have hg₁ : Injective (fun v : {v : V // v ∈ c.support} ↦ f₁ ⟨v.1, Or.inl v.2⟩) := fun v w h ↦
    by_contra fun hne ↦ hf₁ (distTwoAdj_induce_of_mem_cycle_le_five hc hlen subset_union_left
      v.2 w.2 (fun h' ↦ hne (Subtype.ext h'))) h
  obtain ⟨π, hπ⟩ := exists_perm_comp_eq hg₀ hg₁
  have hpart : ∀ x : V, x ∈ c.support ∨ x ∈ cycleInsideVerts ν γ c ∨ x ∈ cycleOutsideVerts ν γ c :=
    fun x ↦ by
      have huniv : ν x ∈ jordanInside J ∪ J ∪ jordanOutside J := by
        rw [jordanInside_union_self_union_jordanOutside]; trivial
      rcases huniv with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl ((mem_range_walkPath_vertex_iff_of_isCycle hD hc x).mp h)
      · exact Or.inr (Or.inr h)
  have hcover : ∀ v : V, v ∈ S₀ ∨ v ∈ S₁ := fun v ↦
    (hpart v).elim (Or.inl ∘ Or.inl) (fun h ↦ h.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr))
  let col : V → Fin m := fun v ↦
    if hv : v ∈ S₀ then f₀ ⟨v, hv⟩ else π (f₁ ⟨v, (hcover v).resolve_left hv⟩)
  have hcol₀ : ∀ {v : V} (hv : v ∈ S₀), col v = f₀ ⟨v, hv⟩ := fun hv ↦ by simp [col, hv]
  have hcol₁ : ∀ {v : V} (hv : v ∈ S₁), col v = π (f₁ ⟨v, hv⟩) := fun {v} hv ↦ by
    by_cases hv₀ : v ∈ S₀
    · rw [hcol₀ hv₀]
      have hv_sup : v ∈ c.support := hv₀.elim id fun hin ↦ hv.elim id fun hout ↦
        (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J) hin hout).elim
      exact (hπ ⟨v, hv_sup⟩).symm
    · simp [col, hv₀]
  have hS₀_adj : ∀ {a b : V} (ha : a ∈ S₀) (hb : b ∈ S₀), DistTwoAdj G a b →
      DistTwoAdj (G.induce S₀) ⟨a, ha⟩ ⟨b, hb⟩ := fun {a b} ha hb hab ↦ by
    rw [distTwoAdj_iff, adjSecondOrder_iff] at hab
    by_cases hboth : a ∈ c.support ∧ b ∈ c.support
    · exact distTwoAdj_induce_of_mem_cycle_le_five hc hlen subset_union_left hboth.1 hboth.2
        (hab.elim SimpleGraph.Adj.ne And.left)
    · rw [distTwoAdj_iff, adjSecondOrder_iff]
      rcases hab with h1 | ⟨hne, x, hax, hxb⟩
      · exact Or.inl h1
      · refine Or.inr ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨x, ?_⟩, hax, hxb⟩
        rcases hpart x with hx | hx | hx
        · exact Or.inl hx
        · exact Or.inr hx
        · rcases ha with ha_c | ha_in
          · rcases hb with hb_c | hb_in
            · exact (hboth ⟨ha_c, hb_c⟩).elim
            · exact (not_adj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts hD hc hb_in hx
                hxb.symm).elim
          · exact (not_adj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts hD hc ha_in hx hax).elim
  have hS₁_adj : ∀ {a b : V} (ha : a ∈ S₁) (hb : b ∈ S₁), DistTwoAdj G a b →
      DistTwoAdj (G.induce S₁) ⟨a, ha⟩ ⟨b, hb⟩ := fun {a b} ha hb hab ↦ by
    rw [distTwoAdj_iff, adjSecondOrder_iff] at hab
    by_cases hboth : a ∈ c.support ∧ b ∈ c.support
    · exact distTwoAdj_induce_of_mem_cycle_le_five hc hlen subset_union_left hboth.1 hboth.2
        (hab.elim SimpleGraph.Adj.ne And.left)
    · rw [distTwoAdj_iff, adjSecondOrder_iff]
      rcases hab with h1 | ⟨hne, x, hax, hxb⟩
      · exact Or.inl h1
      · refine Or.inr ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨x, ?_⟩, hax, hxb⟩
        rcases hpart x with hx | hx | hx
        · exact Or.inl hx
        · rcases ha with ha_c | ha_out
          · rcases hb with hb_c | hb_out
            · exact (hboth ⟨ha_c, hb_c⟩).elim
            · exact (not_adj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts hD hc hx hb_out
                hxb).elim
          · exact (not_adj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts hD hc hx ha_out
              hax.symm).elim
        · exact Or.inr hx
  refine isDistTwoColorable_iff.mpr ⟨col, isDistTwoColoring_iff.mpr fun v w hvw ↦ ?_⟩
  rcases hpart v with hv | hv | hv <;> rcases hpart w with hw | hw | hw
  · rw [hcol₀ (Or.inl hv), hcol₀ (Or.inl hw)]; exact hf₀ (hS₀_adj (Or.inl hv) (Or.inl hw) hvw)
  · rw [hcol₀ (Or.inl hv), hcol₀ (Or.inr hw)]; exact hf₀ (hS₀_adj (Or.inl hv) (Or.inr hw) hvw)
  · rw [hcol₁ (Or.inl hv), hcol₁ (Or.inr hw)]
    exact π.injective.ne (hf₁ (hS₁_adj (Or.inl hv) (Or.inr hw) hvw))
  · rw [hcol₀ (Or.inr hv), hcol₀ (Or.inl hw)]; exact hf₀ (hS₀_adj (Or.inr hv) (Or.inl hw) hvw)
  · rw [hcol₀ (Or.inr hv), hcol₀ (Or.inr hw)]; exact hf₀ (hS₀_adj (Or.inr hv) (Or.inr hw) hvw)
  · exact (not_distTwoAdj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts hD hdeg hc hv hw
      hvw).elim
  · rw [hcol₁ (Or.inr hv), hcol₁ (Or.inl hw)]
    exact π.injective.ne (hf₁ (hS₁_adj (Or.inr hv) (Or.inl hw) hvw))
  · exact (not_distTwoAdj_of_mem_cycleInsideVerts_of_mem_cycleOutsideVerts hD hdeg hc hw hv
      hvw.symm).elim
  · rw [hcol₁ (Or.inr hv), hcol₁ (Or.inr hw)]
    exact π.injective.ne (hf₁ (hS₁_adj (Or.inr hv) (Or.inr hw) hvw))

/-- Inside-Outside Lemma for finite cubic planar graphs and cycles of length `3`, `4`, or `5`. -/
theorem insideOutside_lemma {V : Type*} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    (hcub : ∀ v : V, (G.neighborSet v).ncard = 3) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hlen : c.length = 3 ∨ c.length = 4 ∨ c.length = 5) {m : ℕ}
    (hH₀ : IsDistTwoColorable (G.induce ({v : V | v ∈ c.support} ∪ cycleInsideVerts ν γ c)) m)
    (hH₁ : IsDistTwoColorable (G.induce ({v : V | v ∈ c.support} ∪ cycleOutsideVerts ν γ c)) m) :
    IsDistTwoColorable G m :=
  insideOutside_lemma_of_subcubic hD (fun v ↦ (hcub v).le) hc (by omega) hH₀ hH₁

end InsideOutsideLemma

/-! ### 3. Remark 1: Planar Inversion -/

section PlanarInversion

private lemma add_ofReal_mem_ball_ne (z : ℂ) {r t : ℝ} (ht0 : 0 < t) (htr : t < r) :
    z + (t : ℂ) ∈ Metric.ball z r ∧ z + (t : ℂ) ≠ z :=
  ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht0]; exact htr, fun h ↦ by linarith [Complex.ofReal_eq_zero.mp (add_eq_left.mp h)]⟩

private lemma isPreconnected_punctured_ball (c : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  have hEq : Metric.ball c r \ {c} =
      (c + ·) '' (Metric.ball (0 : ℂ) r \ Metric.closedBall 0 0) := by
    ext z
    simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, Set.mem_singleton_iff,
      Set.mem_image, dist_eq_norm, sub_zero]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨z - c, ⟨h1, fun h ↦ h2 (sub_eq_zero.mp (norm_le_zero_iff.mp h))⟩,
      add_sub_cancel c z⟩, fun ⟨w, ⟨h1, h2⟩, hEq⟩ ↦ ?_⟩
    subst hEq
    exact ⟨by simpa using h1, fun h ↦ h2 (by simp [add_eq_left.mp h])⟩
  rw [hEq]
  exact (TauCeti.Complex.isPreconnected_ball_diff_closedBall le_rfl r).image _
    (continuous_const_add c).continuousOn

private lemma interior_range_eq_empty_of_injective {x y : ℂ} {γ : _root_.Path x y}
    (hγ : Injective γ) : interior (Set.range γ) = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hsub : Metric.ball z r ⊆ Set.range γ := hball.trans interior_subset
  obtain ⟨z', hz'⟩ : (Metric.ball z r \ ({x, y} : Set ℂ)).Nonempty := by
    have hp2 := add_ofReal_mem_ball_ne z (r := r) (show 0 < r / 2 by linarith) (by linarith)
    have hp3 := add_ofReal_mem_ball_ne z (r := r) (show 0 < r / 3 by linarith) (by linarith)
    have hp4 := add_ofReal_mem_ball_ne z (r := r) (show 0 < r / 4 by linarith) (by linarith)
    have h23 : z + ((r / 2 : ℝ) : ℂ) ≠ z + ((r / 3 : ℝ) : ℂ) := fun h ↦ by
      linarith [Complex.ofReal_inj.mp (add_left_cancel h)]
    have h24 : z + ((r / 2 : ℝ) : ℂ) ≠ z + ((r / 4 : ℝ) : ℂ) := fun h ↦ by
      linarith [Complex.ofReal_inj.mp (add_left_cancel h)]
    have h34 : z + ((r / 3 : ℝ) : ℂ) ≠ z + ((r / 4 : ℝ) : ℂ) := fun h ↦ by
      linarith [Complex.ofReal_inj.mp (add_left_cancel h)]
    by_cases h2 : z + ((r / 2 : ℝ) : ℂ) ∈ ({x, y} : Set ℂ)
    · by_cases h3 : z + ((r / 3 : ℝ) : ℂ) ∈ ({x, y} : Set ℂ)
      · refine ⟨z + ((r / 4 : ℝ) : ℂ), hp4.1, fun h4 ↦ ?_⟩
        rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
          first | exact h23 (h2.trans h3.symm) | exact h24 (h2.trans h4.symm) |
            exact h34 (h3.trans h4.symm)
      · exact ⟨_, hp3.1, h3⟩
    · exact ⟨_, hp2.1, h2⟩
  have hopen_sdiff : IsOpen (Metric.ball z r \ ({x, y} : Set ℂ)) :=
    Metric.isOpen_ball.sdiff (Set.Finite.isClosed (Set.toFinite _))
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp hopen_sdiff z' hz'
  have hball'_sub : Metric.ball z' r' ⊆ Set.range γ := fun w hw ↦ hsub (hball' hw).1
  obtain ⟨t₀, ht₀⟩ := hball'_sub (Metric.mem_ball_self hr')
  have ht₀_ne0 : t₀ ≠ 0 := fun h ↦
    (hball' (Metric.mem_ball_self hr')).2 (Or.inl (by simpa [h] using ht₀.symm))
  have ht₀_ne1 : t₀ ≠ 1 := fun h ↦
    (hball' (Metric.mem_ball_self hr')).2 (Or.inr (by simpa [h] using ht₀.symm))
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 (fun h ↦ ht₀_ne0 (Subtype.ext h.symm))
  have ht₀_lt1 : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.2.2 (fun h ↦ ht₀_ne1 (Subtype.ext h))
  let e : I ≃ₜ Set.range γ := γ.rangeHomeomorph hγ
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage γ.continuous) t₀
    (by rw [Set.mem_preimage, ht₀]; exact Metric.mem_ball_self hr')
  set ε : ℝ := min (δ / 2) (min ((t₀ : ℝ) / 2) ((1 - (t₀ : ℝ)) / 2))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le1 : ε ≤ (t₀ : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le2 : ε ≤ (1 - (t₀ : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let t₁ : I := ⟨(t₀ : ℝ) - ε, by linarith, by linarith⟩
  let t₂ : I := ⟨(t₀ : ℝ) + ε, by linarith, by linarith⟩
  have ht₁_mem : γ t₁ ∈ Metric.ball z' r' \ {z'} := ⟨hδ_ball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |((t₀ : ℝ) - ε) - (t₀ : ℝ)| < δ
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]; exact hε_lt_δ), fun h ↦ by
    have := congrArg Subtype.val (hγ (h.trans ht₀.symm)); dsimp [t₁] at this; linarith⟩
  have ht₂_mem : γ t₂ ∈ Metric.ball z' r' \ {z'} := ⟨hδ_ball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |((t₀ : ℝ) + ε) - (t₀ : ℝ)| < δ
    rw [add_sub_cancel_left, abs_of_pos hε_pos]; exact hε_lt_δ), fun h ↦ by
    have := congrArg Subtype.val (hγ (h.trans ht₀.symm)); dsimp [t₂] at this; linarith⟩
  let S : Set ℂ := Metric.ball z' r' \ {z'}
  have hS_sub : S ⊆ Set.range γ := fun w hw ↦ hball'_sub hw.1
  let T : Set ℝ := (fun w : Set.range γ ↦ ((e.symm w : I) : ℝ)) ''
    (((↑) : Set.range γ → ℂ) ⁻¹' S)
  have hT_pre : IsPreconnected T := by
    have hEq : ((↑) : Set.range γ → ℂ) '' (((↑) : Set.range γ → ℂ) ⁻¹' S) = S :=
      Set.image_preimage_eq_iff.mpr (by rwa [Subtype.range_coe_subtype])
    have hpre : IsPreconnected (((↑) : Set.range γ → ℂ) ⁻¹' S) :=
      (Topology.IsInducing.subtypeVal.isPreconnected_image (s := ((↑) : Set.range γ → ℂ) ⁻¹' S)).mp
        (hEq.symm ▸ isPreconnected_punctured_ball z' r')
    exact hpre.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
  have ht₁_T : (t₁ : ℝ) ∈ T := ⟨⟨γ t₁, Set.mem_range_self t₁⟩, ht₁_mem, by simp [e]⟩
  have ht₂_T : (t₂ : ℝ) ∈ T := ⟨⟨γ t₂, Set.mem_range_self t₂⟩, ht₂_mem, by simp [e]⟩
  have ht₀_T : (t₀ : ℝ) ∈ T := hT_pre.ordConnected.out ht₁_T ht₂_T
    ⟨by dsimp [t₁]; linarith, by dsimp [t₂]; linarith⟩
  obtain ⟨⟨w, hw⟩, hwS, hwt₀⟩ := ht₀_T
  have hw_eq : w = z' := by
    have := congrArg (fun p : Set.range γ ↦ (p : ℂ)) (e.apply_symm_apply ⟨w, hw⟩)
    rw [show e.symm ⟨w, hw⟩ = t₀ from Subtype.ext hwt₀] at this
    simpa [e, ht₀] using this.symm
  exact hwS.2 hw_eq

private lemma dense_compl_iUnion_of_finite {ι : Type*} [Finite ι] {F : ι → Set ℂ}
    (hcl : ∀ i, IsClosed (F i)) (hint : ∀ i, interior (F i) = ∅) : Dense (⋃ i, F i)ᶜ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Set.compl_iUnion]
  have hstep : ∀ s : Finset ι, IsOpen (⋂ i ∈ s, (F i)ᶜ) ∧ Dense (⋂ i ∈ s, (F i)ᶜ) := fun s ↦
    Finset.induction_on s ⟨by simp, by simp [dense_univ]⟩ fun a s _ ⟨ho, hd⟩ ↦ by
      have hao : IsOpen (F a)ᶜ := (hcl a).isOpen_compl
      have had : Dense (F a)ᶜ :=
        dense_iff_closure_eq.mpr (by rw [closure_compl, hint a, compl_empty])
      rw [Finset.set_biInter_insert]; exact ⟨hao.inter ho, had.inter_of_isOpen_left hd hao⟩
  simpa using (hstep Finset.univ).2

private lemma dense_compl_planarDrawingSet {V : Type*} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    Dense (SimpleGraph.planarDrawingSet G ν γ)ᶜ := by
  have h1_eq : Set.range ν = ⋃ v : V, ({ν v} : Set ℂ) := by ext z; simp [eq_comm]
  have h1_open : IsOpen (Set.range ν)ᶜ := by
    rw [h1_eq]; exact (isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton).isOpen_compl
  have h1_dense : Dense (Set.range ν)ᶜ := by
    rw [h1_eq]
    refine dense_compl_iUnion_of_finite (fun _ ↦ isClosed_singleton) fun v ↦
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    have hp := add_ofReal_mem_ball_ne z (half_pos hr) (half_lt_self hr)
    exact hp.2 ((interior_subset (hball hp.1) : _ = ν v).trans (interior_subset hz).symm)
  let E := {p : V × V // G.Adj p.1 p.2}
  have h2_dense : Dense (⋃ (u : V) (v : V) (h : G.Adj u v), Set.range (γ h))ᶜ := by
    rw [show (⋃ (u : V) (v : V) (h : G.Adj u v), Set.range (γ h)) = ⋃ e : E, Set.range (γ e.2) by
      ext z; simp [E]]
    exact dense_compl_iUnion_of_finite (fun e : E ↦ (isCompact_range (γ e.2).continuous).isClosed)
      (fun e : E ↦ interior_range_eq_empty_of_injective (hD.injective_arc e.2))
  rw [SimpleGraph.planarDrawingSet_def, Set.compl_union]
  exact h1_dense.inter_of_isOpen_left h2_dense h1_open

private lemma isConnected_sdiff_singleton_of_isOpen_isConnected {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsConnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) : IsConnected (U \ {z₀}) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  set P : Set ℂ := Metric.ball z₀ r \ {z₀}
  have hP_sub : P ⊆ U \ {z₀} := fun z hz ↦ ⟨hball hz.1, hz.2⟩
  have hP_ne : P.Nonempty := ⟨_, add_ofReal_mem_ball_ne z₀ (half_pos hr) (half_lt_self hr)⟩
  have hP_pre : IsPreconnected P := isPreconnected_punctured_ball z₀ r
  refine ⟨hP_ne.mono hP_sub, fun A B hAo hBo hcov hA hB ↦ ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsymm : ∀ (X Y : Set ℂ), IsOpen X → IsOpen Y → U \ {z₀} ⊆ X ∪ Y →
      ((U \ {z₀}) ∩ Y).Nonempty → (U \ {z₀}) ∩ (X ∩ Y) = ∅ → P ⊆ X → False := by
    intro X Y hXo hYo hXY hUY hXY_emp hPX
    have hcovU : U ⊆ (X ∪ Metric.ball z₀ r) ∪ Y := fun z hz ↦ by
      by_cases hzz : z = z₀
      · exact Or.inl (Or.inr (hzz ▸ Metric.mem_ball_self hr))
      · exact (hXY ⟨hz, hzz⟩).elim (Or.inl ∘ Or.inl) Or.inr
    obtain ⟨y, ⟨hyU, _⟩, hyY⟩ := hUY
    obtain ⟨w, hwU, hwX', hwY⟩ := hUc.2 (X ∪ Metric.ball z₀ r) Y (hXo.union Metric.isOpen_ball) hYo
      hcovU ⟨z₀, hz₀, Or.inr (Metric.mem_ball_self hr)⟩ ⟨y, hyU, hyY⟩
    by_cases hwz : w = z₀
    · subst hwz
      obtain ⟨s, hs, hball_s⟩ := Metric.isOpen_iff.mp hYo w hwY
      have hm : 0 < min r s := lt_min hr hs
      have hp := add_ofReal_mem_ball_ne w (half_pos hm) (half_lt_self hm)
      have hw1 : w + ((min r s / 2 : ℝ) : ℂ) ∈ P :=
        ⟨Metric.ball_subset_ball (min_le_left r s) hp.1, hp.2⟩
      have hw2 : w + ((min r s / 2 : ℝ) : ℂ) ∈ Y :=
        hball_s (Metric.ball_subset_ball (min_le_right r s) hp.1)
      have hmem : w + ((min r s / 2 : ℝ) : ℂ) ∈ (U \ {w}) ∩ (X ∩ Y) := ⟨hP_sub hw1, hPX hw1, hw2⟩
      rw [hXY_emp] at hmem; exact hmem
    · have hmem : w ∈ (U \ {z₀}) ∩ (X ∩ Y) :=
        ⟨⟨hwU, hwz⟩, hwX'.elim id fun hwb ↦ hPX ⟨hwb, hwz⟩, hwY⟩
      rw [hXY_emp] at hmem; exact hmem
  by_cases hPA : (P ∩ A).Nonempty
  · by_cases hPB : (P ∩ B).Nonempty
    · obtain ⟨z, hzP, hzAB⟩ := hP_pre A B hAo hBo (hP_sub.trans hcov) hPA hPB
      have hmem : z ∈ (U \ {z₀}) ∩ (A ∩ B) := ⟨hP_sub hzP, hzAB⟩
      rw [hemp] at hmem; exact hmem
    · exact hsymm A B hAo hBo hcov hB hemp fun z hz ↦
        (hcov (hP_sub hz)).elim id fun hzB ↦ (hPB ⟨z, hz, hzB⟩).elim
  · exact hsymm B A hBo hAo (by rwa [Set.union_comm]) hA (by rw [Set.inter_comm B A]; exact hemp)
      fun z hz ↦ (hcov (hP_sub hz)).elim (fun hzA ↦ (hPA ⟨z, hz, hzA⟩).elim) id

/-- Planar inversion (Remark 1): if a cycle `c` in a finite planar drawing has no vertices in its
Jordan exterior, then there exists a planar drawing of `G` in which `c` has no vertices in its
Jordan interior. -/
theorem exists_planarDrawing_empty_inside_of_empty_outside {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hout : cycleOutsideVerts ν γ c = ∅) :
    ∃ (ν' : V → ℂ) (γ' : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν' u) (ν' v)),
      G.IsPlanarDrawing ν' γ' ∧ cycleInsideVerts ν' γ' c = ∅ := by
  set J := Set.range (SimpleGraph.walkPath γ c)
  have hJ : IsJordanCurve J := isJordanCurve_range_walkPath_of_isCycle hD hc
  obtain ⟨z₀, hz₀_in, hz₀_notD⟩ :=
    (dense_compl_planarDrawingSet hD).inter_open_nonempty (jordanInside J)
      hJ.isOpen_jordanInside hJ.jordanInside_nonempty
  let inv : ℂ → ℂ := fun z ↦ (z - z₀)⁻¹
  have hinv_inj : Injective inv := fun a b hab ↦ sub_left_inj.mp (inv_injective hab)
  have hinv_cont : ContinuousOn inv {z₀}ᶜ := fun z hz ↦
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz)).continuousWithinAt
  have hsub_compl : ∀ ⦃a b : V⦄ (h : G.Adj a b), Set.range (γ h) ⊆ {z₀}ᶜ := fun a b h z hz hzz ↦
    hz₀_notD (SimpleGraph.mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, h, hzz ▸ hz⟩))
  let ν' : V → ℂ := fun v ↦ inv (ν v)
  let γ' : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν' a) (ν' b) :=
    fun _ _ h ↦ (γ h).map' (hinv_cont.mono (hsub_compl h))
  have hγ'_coe : ∀ ⦃a b : V⦄ (h : G.Adj a b), ⇑(γ' h) = inv ∘ γ h :=
    fun _ _ h ↦ Path.map'_coe (γ h) (hinv_cont.mono (hsub_compl h))
  have hD' : G.IsPlanarDrawing ν' γ' := SimpleGraph.isPlanarDrawing_iff.mpr
    ⟨hinv_inj.comp hD.injective_vertex,
     fun a b h ↦ by rw [hγ'_coe h]; exact hinv_inj.comp (hD.injective_arc h),
     fun a b h ↦ by rw [hγ'_coe h.symm, hγ'_coe h, Set.range_comp, Set.range_comp, hD.range_symm h],
     fun a b h w hw ↦ by
       rw [hγ'_coe h, Set.image_comp] at hw
       obtain ⟨z, hz, hzw⟩ := hw; exact hD.vertex_notMem_image_Ioo h w (hinv_inj hzw ▸ hz),
     fun a b a' b' h h' hne ↦ by
       rw [hγ'_coe h, hγ'_coe h', Set.image_comp, Set.image_comp]
       refine Set.disjoint_left.mpr ?_
       rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
       exact Set.disjoint_left.mp (hD.disjoint_image_Ioo h h' hne) hx (hinv_inj hyx ▸ hy)⟩
  refine ⟨ν', γ', hD', ?_⟩
  set J' := Set.range (SimpleGraph.walkPath γ' c)
  have hJ'_eq : J' = inv '' J := by
    rw [show J' = ChenYuPlanar.cycleCurve ν' γ' c.support.dropLast from
      range_walkPath_eq_cycleCurve hD' hc,
      show J = ChenYuPlanar.cycleCurve ν γ c.support.dropLast from
      range_walkPath_eq_cycleCurve hD hc]
    ext w
    simp only [ChenYuPlanar.mem_cycleCurve_iff, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, hab, he, t, rfl⟩
      exact ⟨γ hab t, ⟨a, b, hab, he, Set.mem_range_self t⟩, by rw [hγ'_coe hab]; rfl⟩
    · rintro ⟨_, ⟨a, b, hab, he, t, rfl⟩, rfl⟩
      exact ⟨a, b, hab, he, t, by rw [hγ'_coe hab]; rfl⟩
  have hJ' : IsJordanCurve J' := isJordanCurve_range_walkPath_of_isCycle hD' hc
  have hS_pre : IsPreconnected (inv '' (jordanInside J \ {z₀})) :=
    (isConnected_sdiff_singleton_of_isOpen_isConnected hJ.isOpen_jordanInside
      hJ.isConnected_jordanInside hz₀_in).isPreconnected.image inv (hinv_cont.mono fun _ h ↦ h.2)
  have hS_disj : Disjoint (inv '' (jordanInside J \ {z₀})) J' := by
    rw [hJ'_eq]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.mp (disjoint_jordanInside_self J) hx.1 (hinv_inj hyx ▸ hy)
  have hS_unbdd : ¬ Bornology.IsBounded (inv '' (jordanInside J \ {z₀})) := by
    refine TauCeti.not_isBounded_image_sub_inv_of_mem_closure ?_ (fun h ↦ h.2 rfl)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ.isOpen_jordanInside z₀ hz₀_in
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min r ε := lt_min hr hε
    have hp := add_ofReal_mem_ball_ne z₀ (half_pos hm) (half_lt_self hm)
    exact ⟨_, ⟨hball (Metric.ball_subset_ball (min_le_left r ε) hp.1), hp.2⟩,
      by rw [_root_.dist_comm]; exact Metric.ball_subset_ball (min_le_right r ε) hp.1⟩
  have hS_out : inv '' (jordanInside J \ {z₀}) ⊆ jordanOutside J' :=
    (hJ'.subset_jordanInside_or_jordanOutside hS_pre hS_disj).elim
      (fun hIn ↦ (hS_unbdd (hJ'.isBounded_jordanInside.subset hIn)).elim) id
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv_in'
  have hv_notJ' : ν' v ∉ J' := (mem_jordanInside_iff.mp hv_in').2
  have hv_notJ : ν v ∉ J := fun h ↦ hv_notJ' (hJ'_eq ▸ ⟨ν v, h, rfl⟩)
  have hv_in : ν v ∈ jordanInside J := by
    have huniv : ν v ∈ jordanInside J ∪ J ∪ jordanOutside J := by
      rw [jordanInside_union_self_union_jordanOutside]; trivial
    rcases huniv with (h | h) | h
    · exact h
    · exact (hv_notJ h).elim
    · have : v ∈ cycleOutsideVerts ν γ c := h
      rw [hout] at this; exact this.elim
  have hv_ne : ν v ≠ z₀ := fun h ↦
    hz₀_notD (SimpleGraph.mem_planarDrawingSet_iff.mpr (Or.inl ⟨v, h⟩))
  exact Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside J') hv_in'
    (hS_out ⟨ν v, ⟨hv_in, hv_ne⟩, rfl⟩)

/-- If a cycle `c` in a finite planar drawing has either empty interior or empty exterior, then
there exists a planar drawing of `G` in which `c` has empty interior. -/
theorem exists_planarDrawing_empty_inside_of_empty_or_empty {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (h : cycleInsideVerts ν γ c = ∅ ∨ cycleOutsideVerts ν γ c = ∅) :
    ∃ (ν' : V → ℂ) (γ' : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν' u) (ν' v)),
      G.IsPlanarDrawing ν' γ' ∧ cycleInsideVerts ν' γ' c = ∅ :=
  h.elim (fun hin ↦ ⟨ν, γ, hD, hin⟩) (exists_planarDrawing_empty_inside_of_empty_outside hD hc)

end PlanarInversion

/-! ### 4. Theta-Triad Separation Lemma -/

section ThetaTriadSeparation

/-- The trace of `P.append Q.reverse` in a planar drawing is the union of the traces of `P` and
`Q`. -/
theorem range_walkPath_append_reverse {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b : V} (P Q : G.Walk a b) :
    Set.range (SimpleGraph.walkPath γ (P.append Q.reverse)) =
      Set.range (SimpleGraph.walkPath γ P) ∪ Set.range (SimpleGraph.walkPath γ Q) := by
  ext z
  simp only [Set.mem_union, ChenYuPlanar.mem_range_walkPath_iff_edges hD, Walk.edges_append,
    Walk.edges_reverse, List.mem_append, List.mem_reverse]
  constructor
  · rintro (rfl | ⟨x, y, hxy, heP | heQ, hz⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨x, y, hxy, heP, hz⟩)
    · exact Or.inr (Or.inr ⟨x, y, hxy, heQ, hz⟩)
  · rintro ((rfl | ⟨x, y, hxy, heP, hz⟩) | (rfl | ⟨x, y, hxy, heQ, hz⟩))
    · exact Or.inl rfl
    · exact Or.inr ⟨x, y, hxy, Or.inl heP, hz⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, y, hxy, Or.inr heQ, hz⟩

private lemma vertex_mem_image_Ioo_walkPath {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b x : V} (hab : a ≠ b) {P : G.Walk a b} (hP : P.IsPath) (hx : x ∈ P.support)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    ν x ∈ SimpleGraph.walkPath γ P '' Ioo (0 : I) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_walkPath hP hab)]
  exact ⟨ChenYuPlanar.vertex_mem_range_walkPath hD P hx, by
    simp [hD.injective_vertex.ne hxa, hD.injective_vertex.ne hxb]⟩

private lemma vertex_notMem_range_walkPath_of_notMem_support {V : Type*} {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {a b w : V} {P : G.Walk a b} (hw : w ∉ P.support) :
    ν w ∉ Set.range (SimpleGraph.walkPath γ P) := by
  rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD P]
  rintro (h | ⟨x, y, hxy, he, hz⟩)
  · exact hw (hD.injective_vertex h ▸ P.start_mem_support)
  · exact hD.vertex_notMem_range hxy
      (by rintro rfl; exact hw (Walk.fst_mem_support_of_mem_edges P he))
      (by rintro rfl; exact hw (Walk.snd_mem_support_of_mem_edges P he)) hz

private lemma edge_Ioo_disjoint_range_walkPath {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b v w : V} {P : G.Walk a b} (hvw : G.Adj v w) (hw : w ∉ P.support) :
    Disjoint (γ hvw '' Ioo (0 : I) 1) (Set.range (SimpleGraph.walkPath γ P)) := by
  refine Set.disjoint_left.mpr fun z hz hzP ↦ ?_
  rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD P] at hzP
  rcases hzP with rfl | ⟨x, y, hxy, he, hze⟩
  · exact hD.vertex_notMem_image_Ioo hvw a hz
  · have hne : s(v, w) ≠ s(x, y) := fun hEq ↦ by
      have hw_mem : w ∈ s(x, y) := hEq ▸ Sym2.mem_mk_right v w
      rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
      · exact hw (Walk.fst_mem_support_of_mem_edges P he)
      · exact hw (Walk.snd_mem_support_of_mem_edges P he)
    exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne hvw hxy hne) hz hze

/-- Theta-triad Jordan separation lemma: given three internally vertex-disjoint, pairwise
edge-disjoint paths `P₁, P₂, P₃` between `a ≠ b` such that no vertex lies inside the cycle
`P₁ ∪ P₂`, an internal vertex `u` of `P₁` and an external neighbor `w` of an internal vertex `v`
of `P₂` are separated by the Jordan curve `P₂ ∪ P₃`. -/
theorem jordanSeparates_of_thetaPaths {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b : V} (hab : a ≠ b) {P₁ P₂ P₃ : G.Walk a b} (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hP₃ : P₃.IsPath)
    (hV₁₂ : ∀ x ∈ P₁.support, x ∈ P₂.support → x = a ∨ x = b)
    (hV₂₃ : ∀ x ∈ P₂.support, x ∈ P₃.support → x = a ∨ x = b)
    (hV₁₃ : ∀ x ∈ P₁.support, x ∈ P₃.support → x = a ∨ x = b)
    (hE₁₂ : ∀ e ∈ P₁.edges, e ∉ P₂.edges)
    (hE₂₃ : ∀ e ∈ P₂.edges, e ∉ P₃.edges)
    (hE₁₃ : ∀ e ∈ P₁.edges, e ∉ P₃.edges)
    (hempty : ∀ x : V,
      ν x ∉ TauCeti.jordanInside
        (Set.range (SimpleGraph.walkPath γ P₁) ∪ Set.range (SimpleGraph.walkPath γ P₂)))
    {z u v w : V} (hz_mem : z ∈ P₃.support) (hza : z ≠ a) (hzb : z ≠ b)
    (hu_mem : u ∈ P₁.support) (hua : u ≠ a) (hub : u ≠ b)
    (hv_mem : v ∈ P₂.support) (hva : v ≠ a) (hvb : v ≠ b)
    (hvw : G.Adj v w) (hw_not : w ∉ P₁.support ∧ w ∉ P₂.support ∧ w ∉ P₃.support) :
    TauCeti.JordanSeparates
      (Set.range (SimpleGraph.walkPath γ P₂) ∪ Set.range (SimpleGraph.walkPath γ P₃))
      (ν u) (ν w) := by
  set γ₁ := SimpleGraph.walkPath γ P₁
  set γ₂ := SimpleGraph.walkPath γ P₂
  set γ₃ := SimpleGraph.walkPath γ P₃
  have hΘ : IsThetaTriad γ₁ γ₂ γ₃ :=
    ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths hD hab hP₁ hP₂ hP₃
      hV₁₂ hV₂₃ hV₁₃ hE₁₂ hE₂₃ hE₁₃
  have hJC₂₃ : IsJordanCurve (Set.range γ₂ ∪ Set.range γ₃) := hΘ.isJordanCurve_union_mid
  have hJC₁₃ : IsJordanCurve (Set.range γ₁ ∪ Set.range γ₃) := hΘ.isJordanCurve_union_right
  have hz_Ioo : ν z ∈ γ₃ '' Ioo (0 : I) 1 :=
    vertex_mem_image_Ioo_walkPath hD hab hP₃ hz_mem hza hzb
  have hu_Ioo : ν u ∈ γ₁ '' Ioo (0 : I) 1 :=
    vertex_mem_image_Ioo_walkPath hD hab hP₁ hu_mem hua hub
  have hv_Ioo : ν v ∈ γ₂ '' Ioo (0 : I) 1 :=
    vertex_mem_image_Ioo_walkPath hD hab hP₂ hv_mem hva hvb
  have hw_notΘ : ν w ∉ thetaSet γ₁ γ₂ γ₃ := by
    rw [mem_thetaSet_iff]; push Not
    exact ⟨vertex_notMem_range_walkPath_of_notMem_support hD hw_not.1,
      vertex_notMem_range_walkPath_of_notMem_support hD hw_not.2.1,
      vertex_notMem_range_walkPath_of_notMem_support hD hw_not.2.2⟩
  set K : Set ℂ := γ hvw '' Ioc (0 : I) 1
  have hK_pre : IsPreconnected K :=
    (isPreconnected_Ioc : IsPreconnected (Ioc (0 : I) 1)).image (γ hvw)
      (γ hvw).continuous.continuousOn
  have hw_K : ν w ∈ K := ⟨1, ⟨zero_lt_one, le_rfl⟩, (γ hvw).target⟩
  have hv_clK : ν v ∈ closure K := by
    have h0_cl : (0 : I) ∈ closure (Ioc (0 : I) 1) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨⟨δ, hδ_pos.le, (min_le_right _ _).trans (by norm_num)⟩,
        ⟨hδ_pos, (min_le_right _ _).trans (by norm_num)⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    simpa only [(γ hvw).source] using
      image_closure_subset_closure_image (γ hvw).continuous ⟨0, h0_cl, rfl⟩
  have hK_sub : K ⊆ (thetaSet γ₁ γ₂ γ₃)ᶜ := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    by_cases hteq : t = 1
    · simpa [hteq] using hw_notΘ
    · have ht_Ioo : t ∈ Ioo (0 : I) 1 := ⟨ht0, lt_of_le_of_ne ht1 hteq⟩
      rw [Set.mem_compl_iff, mem_thetaSet_iff]; push Not
      exact ⟨Set.disjoint_left.mp (edge_Ioo_disjoint_range_walkPath hD hvw hw_not.1)
          ⟨t, ht_Ioo, rfl⟩,
        Set.disjoint_left.mp (edge_Ioo_disjoint_range_walkPath hD hvw hw_not.2.1) ⟨t, ht_Ioo, rfl⟩,
        Set.disjoint_left.mp (edge_Ioo_disjoint_range_walkPath hD hvw hw_not.2.2) ⟨t, ht_Ioo, rfl⟩⟩
  have hK_disj13 : Disjoint K (Set.range γ₁ ∪ Set.range γ₃) :=
    Set.disjoint_left.mpr fun x hxK hx13 ↦ hK_sub hxK (by
      rw [mem_thetaSet_iff]; exact hx13.elim Or.inl (Or.inr ∘ Or.inr))
  rcases hΘ.crosscut_trichotomy with hcross₂ | hcross₃ | hcross₁
  · have hu_out : ν u ∈ jordanOutside (Set.range γ₂ ∪ Set.range γ₃) := by
      have hpre : IsPreconnected (γ₁ '' Ioo (0 : I) 1) :=
        isPreconnected_Ioo.image γ₁ γ₁.continuous.continuousOn
      rcases hJC₂₃.subset_jordanInside_or_jordanOutside hpre hΘ.disjoint_image_Ioo_left_union with
          hIn | hOut
      · rw [jordanInside_def] at hIn
        exact (hΘ.not_crosscut_left_right_and_mid_right ⟨hcross₂, hIn⟩).elim
      · exact hOut hu_Ioo
    have hw_mem : ν w ∈ (thetaSet γ₁ γ₂ γ₃)ᶜ := hw_notΘ
    rw [hΘ.compl_thetaSet_eq_union_of_crosscut_left_right hcross₂] at hw_mem
    rcases hw_mem with (hw_out13 | hw_in12) | hw_in32
    · rw [← jordanOutside_def] at hw_out13
      have hK_out13 : K ⊆ jordanOutside (Set.range γ₁ ∪ Set.range γ₃) :=
        (hJC₁₃.subset_jordanInside_or_jordanOutside hK_pre hK_disj13).elim
          (fun hIn ↦ (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
            (hIn hw_K) hw_out13).elim) id
      have hv_cl : ν v ∈ closure (jordanOutside (Set.range γ₁ ∪ Set.range γ₃)) :=
        closure_mono hK_out13 hv_clK
      rw [hJC₁₃.closure_jordanOutside] at hv_cl
      exact (hv_cl (mem_jordanInside_iff.mpr (hcross₂ hv_Ioo))).elim
    · exact (hempty w (mem_jordanInside_iff.mpr hw_in12)).elim
    · rw [Set.union_comm (Set.range γ₃) (Set.range γ₂)] at hw_in32
      exact jordanSeparates_iff.mpr (Or.inr ⟨hu_out, mem_jordanInside_iff.mpr hw_in32⟩)
  · exact (hempty z (mem_jordanInside_iff.mpr (hcross₃ hz_Ioo))).elim
  · have hu_in : ν u ∈ jordanInside (Set.range γ₂ ∪ Set.range γ₃) :=
      mem_jordanInside_iff.mpr (hcross₁ hu_Ioo)
    have hw_mem : ν w ∈ (thetaSet γ₂ γ₁ γ₃)ᶜ := by rwa [thetaSet_comm₁₂]
    rw [hΘ.symm₁₂.compl_thetaSet_eq_union_of_crosscut_left_right hcross₁] at hw_mem
    rcases hw_mem with (hw_out23 | hw_in21) | hw_in31
    · exact jordanSeparates_iff.mpr (Or.inl ⟨hu_in, mem_jordanOutside_iff.mpr hw_out23⟩)
    · rw [Set.union_comm (Set.range γ₂) (Set.range γ₁)] at hw_in21
      exact (hempty w (mem_jordanInside_iff.mpr hw_in21)).elim
    · rw [Set.union_comm (Set.range γ₃) (Set.range γ₁), ← jordanInside_def] at hw_in31
      have hK_in13 : K ⊆ jordanInside (Set.range γ₁ ∪ Set.range γ₃) :=
        (hJC₁₃.subset_jordanInside_or_jordanOutside hK_pre hK_disj13).elim id
          (fun hOut ↦ (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
            hw_in31 (hOut hw_K)).elim)
      have hv_cl : ν v ∈ closure (jordanInside (Set.range γ₁ ∪ Set.range γ₃)) :=
        closure_mono hK_in13 hv_clK
      rw [hJC₁₃.closure_jordanInside] at hv_cl
      have hv_in13 : ν v ∈ jordanInside (Set.range γ₁ ∪ Set.range γ₃) :=
        mem_jordanInside_iff.mpr ⟨hv_cl,
          Set.disjoint_left.mp hΘ.disjoint_image_Ioo_mid_union hv_Ioo⟩
      have hpre₂ : IsPreconnected (γ₂ '' Ioo (0 : I) 1) :=
        isPreconnected_Ioo.image γ₂ γ₂.continuous.continuousOn
      rcases hJC₁₃.subset_jordanInside_or_jordanOutside hpre₂ hΘ.disjoint_image_Ioo_mid_union with
          hIn | hOut
      · rw [jordanInside_def] at hIn
        exact (hΘ.not_crosscut_left_right_and_mid_right ⟨hIn, hcross₁⟩).elim
      · exact (Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
          hv_in13 (hOut hv_Ioo)).elim

end ThetaTriadSeparation

end Papers.arxiv_2511_09391

end
