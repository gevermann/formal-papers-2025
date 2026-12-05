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

public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

/-!
# Distance-2 Coloring Foundations and Wegner's 7-Vertex Graph

Foundational definitions for distance-2 adjacency and distance-2 vertex coloring, subcubic degree
bounds in `SimpleGraph.graphPower 2`, and Wegner's 7-vertex sharpness example from Section 1 of
Elvin, Fejzić, and Kim (`arXiv:2511.09391v1`, `wegner2025.tex`).

## Main declarations

* `Papers.arxiv_2511_09391.AdjSecondOrder`, `Papers.arxiv_2511_09391.DistTwoAdj`,
  `Papers.arxiv_2511_09391.IsDistTwoColoring`, `Papers.arxiv_2511_09391.IsDistTwoColorable`:
  second-order adjacency (`\sim_2`), distance-2 adjacency (`\sim`), valid distance-2 `m`-coloring,
  and distance-2 `m`-colorability.
* `Papers.arxiv_2511_09391.distTwoAdj_iff_graphPower_two_adj`,
  `Papers.arxiv_2511_09391.isDistTwoColorable_iff_colorable_graphPower_two`,
  `Papers.arxiv_2511_09391.ncard_neighborSet_graphPower_two_le_three_mul`,
  `Papers.arxiv_2511_09391.ncard_neighborSet_graphPower_two_le_nine`: equivalence with proper
  coloring of `G.graphPower 2` and open-neighborhood cardinality bounds in finite subcubic graphs.
* `Papers.arxiv_2511_09391.wegnerSevenGraph`, `Papers.arxiv_2511_09391.wegnerSevenVertex`,
  `Papers.arxiv_2511_09391.isPlanarDrawing_wegnerSevenGraph`,
  `Papers.arxiv_2511_09391.graphPower_two_wegnerSevenGraph`,
  `Papers.arxiv_2511_09391.chromaticNumber_graphPower_two_wegnerSevenGraph`: Wegner's 7-vertex
  subcubic planar graph whose square is `⊤` and requires `7` colors.

## Source correspondence

Corresponds to `wegner2025.tex` (`arXiv:2511.09391v1`, Section 1):
* Lines 91–95 (`\sim_1`, `\sim_2`, `\sim`): `AdjSecondOrder`, `DistTwoAdj`, `IsDistTwoColoring`,
  `IsDistTwoColorable`, `distTwoAdj_iff_graphPower_two_adj`,
  `isDistTwoColorable_iff_colorable_graphPower_two`,
  `ncard_neighborSet_graphPower_two_le_three_mul`, `ncard_neighborSet_graphPower_two_le_nine`.
* `\label{wegner}` (lines 50–69, 94): `wegnerSevenGraph`, `wegnerSevenVertex`,
  `isPlanarDrawing_wegnerSevenGraph`, `isTopologicallyPlanar_wegnerSevenGraph`,
  `ncard_neighborSet_wegnerSevenGraph_le_three`, `wegnerSevenGraph_distTwoAdj_iff`,
  `graphPower_two_wegnerSevenGraph`, `isDistTwoColorable_seven_wegnerSevenGraph`,
  `not_isDistTwoColorable_six_wegnerSevenGraph`,
  `chromaticNumber_graphPower_two_wegnerSevenGraph`.
-/

public section

namespace Papers.arxiv_2511_09391

open Complex Function Set SimpleGraph Topology

/-! ### 1. Distance-2 Relations and Distance-2 Coloring -/

section DistTwoColoring

/-- Two vertices `v` and `w` in `G` are *neighbors of second order* when they are distinct and share
at least one common neighbor `u` in `G`. -/
def AdjSecondOrder {V : Type*} (G : SimpleGraph V) (v w : V) : Prop :=
  v ≠ w ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w

/-- Explicit unfolding of `AdjSecondOrder`. -/
theorem adjSecondOrder_def {V : Type*} (G : SimpleGraph V) (v w : V) :
    AdjSecondOrder G v w ↔ v ≠ w ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w := Iff.rfl

@[simp, grind =] theorem adjSecondOrder_iff {V : Type*} {G : SimpleGraph V} {v w : V} :
    AdjSecondOrder G v w ↔ v ≠ w ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w := Iff.rfl

/-- Second-order adjacency is symmetric. -/
theorem AdjSecondOrder.symm {V : Type*} {G : SimpleGraph V} {v w : V} (h : AdjSecondOrder G v w) :
    AdjSecondOrder G w v := ⟨h.1.symm, let ⟨u, hvu, huw⟩ := h.2; ⟨u, huw.symm, hvu.symm⟩⟩

/-- Second-order adjacency is irreflexive. -/
theorem not_adjSecondOrder_self {V : Type*} (G : SimpleGraph V) (v : V) : ¬ AdjSecondOrder G v v :=
  fun h ↦ h.1 rfl

/-- Two vertices `v` and `w` in `G` are *distance-2 adjacent* when they are adjacent in `G` or are
neighbors of second order in `G`. -/
def DistTwoAdj {V : Type*} (G : SimpleGraph V) (v w : V) : Prop := G.Adj v w ∨ AdjSecondOrder G v w

/-- Explicit unfolding of `DistTwoAdj`. -/
theorem distTwoAdj_def {V : Type*} (G : SimpleGraph V) (v w : V) :
    DistTwoAdj G v w ↔ G.Adj v w ∨ AdjSecondOrder G v w := Iff.rfl

@[simp, grind =] theorem distTwoAdj_iff {V : Type*} {G : SimpleGraph V} {v w : V} :
    DistTwoAdj G v w ↔ G.Adj v w ∨ AdjSecondOrder G v w := Iff.rfl

/-- Distance-2 adjacency is symmetric. -/
theorem DistTwoAdj.symm {V : Type*} {G : SimpleGraph V} {v w : V} (h : DistTwoAdj G v w) :
    DistTwoAdj G w v := h.elim (Or.inl ∘ SimpleGraph.Adj.symm) (Or.inr ∘ AdjSecondOrder.symm)

/-- Distance-2 adjacency is irreflexive. -/
theorem not_distTwoAdj_self {V : Type*} (G : SimpleGraph V) (v : V) : ¬ DistTwoAdj G v v :=
  fun h ↦ h.elim (fun ha ↦ ha.ne rfl) (not_adjSecondOrder_self G v)

/-- Distance-2 adjacency in `G` coincides with adjacency in the graph square `G.graphPower 2`. -/
theorem distTwoAdj_iff_graphPower_two_adj {V : Type*} {G : SimpleGraph V} {v w : V} :
    DistTwoAdj G v w ↔ (G.graphPower 2).Adj v w := by
  rw [distTwoAdj_def, adjSecondOrder_def, graphPower_adj]
  refine ⟨?_, fun ⟨hne, hed⟩ ↦ ?_⟩
  · rintro (h | ⟨hne, u, hvu, huw⟩)
    · exact ⟨h.ne, (G.edist_le (.cons h .nil)).trans (by norm_num)⟩
    · exact ⟨hne, (G.edist_le (.cons hvu (.cons huw .nil))).trans_eq (by norm_num)⟩
  · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hed)
    have hplen : p.length ≤ 2 := Nat.cast_le.mp (hp ▸ hed : (p.length : ℕ∞) ≤ (2 : ℕ))
    match p with
    | .nil => exact (hne rfl).elim
    | .cons h1 .nil => exact Or.inl h1
    | .cons h1 (.cons h2 .nil) => exact Or.inr ⟨hne, _, h1, h2⟩
    | .cons _ (.cons _ (.cons _ _)) => simp at hplen

/-- A *distance-2 `m`-coloring* of `G` assigns distinct colors in `Fin m` to every pair of
distance-2 adjacent vertices. -/
def IsDistTwoColoring {V : Type*} (G : SimpleGraph V) (m : ℕ) (c : V → Fin m) : Prop :=
  ∀ ⦃v w : V⦄, DistTwoAdj G v w → c v ≠ c w

/-- Explicit unfolding of `IsDistTwoColoring`. -/
theorem isDistTwoColoring_def {V : Type*} (G : SimpleGraph V) (m : ℕ) (c : V → Fin m) :
    IsDistTwoColoring G m c ↔ ∀ ⦃v w : V⦄, DistTwoAdj G v w → c v ≠ c w := Iff.rfl

@[simp, grind =] theorem isDistTwoColoring_iff {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {c : V → Fin m} : IsDistTwoColoring G m c ↔ ∀ ⦃v w : V⦄, DistTwoAdj G v w → c v ≠ c w := Iff.rfl

/-- A graph `G` is *distance-2 `m`-colorable* when it admits a distance-2 `m`-coloring. -/
def IsDistTwoColorable {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ c : V → Fin m, IsDistTwoColoring G m c

/-- Explicit unfolding of `IsDistTwoColorable`. -/
theorem isDistTwoColorable_def {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    IsDistTwoColorable G m ↔ ∃ c : V → Fin m, IsDistTwoColoring G m c := Iff.rfl

@[simp, grind =] theorem isDistTwoColorable_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} :
    IsDistTwoColorable G m ↔ ∃ c : V → Fin m, IsDistTwoColoring G m c := Iff.rfl

/-- Distance-2 `m`-colorability of `G` is equivalent to `m`-colorability of `G.graphPower 2`. -/
theorem isDistTwoColorable_iff_colorable_graphPower_two {V : Type*} {G : SimpleGraph V} {m : ℕ} :
    IsDistTwoColorable G m ↔ (G.graphPower 2).Colorable m := by
  rw [isDistTwoColorable_def]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨Coloring.mk c fun h ↦ hc (distTwoAdj_iff_graphPower_two_adj.mpr h)⟩,
    fun ⟨C⟩ ↦ ⟨C, fun _ _ h ↦ C.valid (distTwoAdj_iff_graphPower_two_adj.mp h)⟩⟩

/-- Monotonicity of distance-2 colorability in the number of colors. -/
theorem IsDistTwoColorable.mono {V : Type*} {G : SimpleGraph V} {m n : ℕ} (hmn : m ≤ n)
    (h : IsDistTwoColorable G m) : IsDistTwoColorable G n :=
  isDistTwoColorable_iff_colorable_graphPower_two.mpr
    ((isDistTwoColorable_iff_colorable_graphPower_two.mp h).mono hmn)

/-- Graph isomorphisms preserve and reflect distance-2 colorability. -/
theorem isDistTwoColorable_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} : IsDistTwoColorable G m ↔ IsDistTwoColorable H m := by
  simp_rw [isDistTwoColorable_iff_colorable_graphPower_two]; exact colorable_congr (e.graphPower 2)

/-- Removing an adjacent neighbor `v` from `G.neighborSet u` in a finite subcubic graph leaves at
most `2` neighbors. -/
theorem ncard_neighborSet_sdiff_singleton_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ 3) {u v : V}
    (huv : G.Adj u v) : (G.neighborSet u \ {v}).ncard ≤ 2 := by
  have hv_mem : v ∈ G.neighborSet u := huv
  have h1 := Set.ncard_sdiff_singleton_add_one hv_mem (Set.toFinite _)
  have h2 := hdeg u; omega

/-- In any finite subcubic graph `G`, every vertex `v` has at most `3 * (G.neighborSet v).ncard`
neighbors in `G.graphPower 2`. -/
theorem ncard_neighborSet_graphPower_two_le_three_mul {V : Type*} [Finite V]
    {G : SimpleGraph V} (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ 3) (v : V) :
    ((G.graphPower 2).neighborSet v).ncard ≤ 3 * (G.neighborSet v).ncard := by
  classical
  let Nv : Finset V := (Set.toFinite (G.neighborSet v)).toFinset
  let F : V → Finset V := fun u ↦ (Set.toFinite (G.neighborSet u \ {v})).toFinset
  have hsub : (G.graphPower 2).neighborSet v ⊆ G.neighborSet v ∪ ↑(Nv.biUnion F) := by
    intro w hw
    rw [mem_neighborSet, ← distTwoAdj_iff_graphPower_two_adj, distTwoAdj_def,
      adjSecondOrder_def] at hw
    rcases hw with h1 | ⟨hne, u, hvu, huw⟩
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u,
        (Set.Finite.mem_toFinset _).mpr hvu,
        (Set.Finite.mem_toFinset _).mpr ⟨huw, fun hwv ↦ hne hwv.symm⟩⟩))
  have hle1 := Set.ncard_le_ncard hsub ((Set.toFinite _).union (Finset.finite_toSet _))
  have hle2 := Set.ncard_union_le (G.neighborSet v) ↑(Nv.biUnion F)
  rw [Set.ncard_coe_finset] at hle2
  have hle3 : (Nv.biUnion F).card ≤ ∑ u ∈ Nv, (F u).card := Finset.card_biUnion_le
  have hsum : ∑ u ∈ Nv, (F u).card ≤ ∑ _u ∈ Nv, 2 := Finset.sum_le_sum fun u hu ↦ by
    have hvu : G.Adj v u := (Set.Finite.mem_toFinset _).mp hu
    have hcard_eq : (F u).card = (G.neighborSet u \ {v}).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hcard_eq ▸ ncard_neighborSet_sdiff_singleton_le_two hdeg hvu.symm
  have hNv_card : Nv.card = (G.neighborSet v).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [Finset.sum_const, smul_eq_mul, hNv_card] at hsum; omega

/-- In any finite subcubic graph `G`, every vertex has at most `9` neighbors in `G.graphPower 2`. -/
theorem ncard_neighborSet_graphPower_two_le_nine {V : Type*} [Finite V] {G : SimpleGraph V}
    (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ 3) (v : V) :
    ((G.graphPower 2).neighborSet v).ncard ≤ 9 := by
  have h1 := ncard_neighborSet_graphPower_two_le_three_mul hdeg v; have h2 := hdeg v; omega

end DistTwoColoring

/-! ### 2. Wegner's 7-Vertex Graph -/

section WegnerSevenGraph

/-- Wegner's 7-vertex subcubic planar graph on `Fin 7`, with center vertex `0`, spoke-subdivision
vertices `1, 2, 3`, and outer triangle `4, 5, 6`. -/
def wegnerSevenGraph : SimpleGraph (Fin 7) where
  Adj u v := s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 5), s(3, 6),
    s(4, 5), s(5, 6), s(6, 4)} : Finset (Sym2 (Fin 7)))
  symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap (a := v)]⟩
  loopless := ⟨fun v ↦ by fin_cases v <;> decide⟩

/-- Explicit unfolding of `wegnerSevenGraph`. -/
theorem wegnerSevenGraph_def (u v : Fin 7) :
    wegnerSevenGraph.Adj u v ↔ s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 5), s(3, 6),
      s(4, 5), s(5, 6), s(6, 4)} : Finset (Sym2 (Fin 7))) := Iff.rfl

@[simp, grind =] theorem wegnerSevenGraph_adj {u v : Fin 7} :
    wegnerSevenGraph.Adj u v ↔ s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 5), s(3, 6),
      s(4, 5), s(5, 6), s(6, 4)} : Finset (Sym2 (Fin 7))) := Iff.rfl

/-- Adjacency in `wegnerSevenGraph` is decidable. -/
instance instDecidableRelWegnerSevenGraphAdj : DecidableRel wegnerSevenGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 4),
    s(2, 5), s(3, 6), s(4, 5), s(5, 6), s(6, 4)} : Finset (Sym2 (Fin 7)))))

/-- Explicit straight-line vertex placement of `wegnerSevenGraph` in `ℂ`. -/
noncomputable def wegnerSevenVertex : Fin 7 → ℂ
  | 0 => 0 | 1 => 2 * Complex.I | 2 => -2 - Complex.I | 3 => 2 - Complex.I
  | 4 => 4 * Complex.I | 5 => -4 - 2 * Complex.I | 6 => 4 - 2 * Complex.I

/-- Explicit unfolding of `wegnerSevenVertex`. -/
theorem wegnerSevenVertex_def (i : Fin 7) :
    wegnerSevenVertex i = match i with
      | 0 => 0 | 1 => 2 * Complex.I | 2 => -2 - Complex.I | 3 => 2 - Complex.I
      | 4 => 4 * Complex.I | 5 => -4 - 2 * Complex.I | 6 => 4 - 2 * Complex.I := by rfl

@[simp, grind =] theorem wegnerSevenVertex_zero : wegnerSevenVertex 0 = 0 := by rfl
@[simp, grind =] theorem wegnerSevenVertex_one : wegnerSevenVertex 1 = 2 * Complex.I := by rfl
@[simp, grind =] theorem wegnerSevenVertex_two : wegnerSevenVertex 2 = -2 - Complex.I := by rfl
@[simp, grind =] theorem wegnerSevenVertex_three : wegnerSevenVertex 3 = 2 - Complex.I := by rfl
@[simp, grind =] theorem wegnerSevenVertex_four : wegnerSevenVertex 4 = 4 * Complex.I := by rfl
@[simp, grind =] theorem wegnerSevenVertex_five : wegnerSevenVertex 5 = -4 - 2 * Complex.I := by rfl
@[simp, grind =] theorem wegnerSevenVertex_six : wegnerSevenVertex 6 = 4 - 2 * Complex.I := by rfl

private lemma wegnerSevenVertex_re_im (i : Fin 7) :
    (wegnerSevenVertex i).re =
      (match i with | 0 => 0 | 1 => 0 | 2 => -2 | 3 => 2 | 4 => 0 | 5 => -4 | 6 => 4) ∧
    (wegnerSevenVertex i).im =
      (match i with | 0 => 0 | 1 => 2 | 2 => -1 | 3 => -1 | 4 => 4 | 5 => -2 | 6 => -2) := by
  fin_cases i <;> simp

private lemma injective_wegnerSevenVertex : Injective wegnerSevenVertex := by
  intro i j hij
  have hre := (wegnerSevenVertex_re_im i).1.symm.trans
    ((congrArg Complex.re hij).trans (wegnerSevenVertex_re_im j).1)
  have him := (wegnerSevenVertex_re_im i).2.symm.trans
    ((congrArg Complex.im hij).trans (wegnerSevenVertex_re_im j).2)
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; linarith)

/-- Explicit straight-line topological planar drawing of `wegnerSevenGraph` in `ℂ`. -/
theorem isPlanarDrawing_wegnerSevenGraph :
    wegnerSevenGraph.IsPlanarDrawing wegnerSevenVertex
      (fun u v _ ↦ _root_.Path.segment (wegnerSevenVertex u) (wegnerSevenVertex v)) := by
  refine isPlanarDrawing_iff.mpr ⟨injective_wegnerSevenVertex,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (injective_wegnerSevenVertex.ne h.ne),
    fun u v _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
  · intro u v h w ⟨t, ⟨ht0, ht1⟩, htw⟩
    change (0 : ℝ) < (t : ℝ) at ht0; change (t : ℝ) < 1 at ht1
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htw
    have hre : (1 - (t : ℝ)) * (wegnerSevenVertex u).re + (t : ℝ) * (wegnerSevenVertex v).re =
        (wegnerSevenVertex w).re := by simpa using congrArg Complex.re htw
    have him : (1 - (t : ℝ)) * (wegnerSevenVertex u).im + (t : ℝ) * (wegnerSevenVertex v).im =
        (wegnerSevenVertex w).im := by simpa using congrArg Complex.im htw
    rw [(wegnerSevenVertex_re_im u).1, (wegnerSevenVertex_re_im v).1,
      (wegnerSevenVertex_re_im w).1] at hre
    rw [(wegnerSevenVertex_re_im u).2, (wegnerSevenVertex_re_im v).2,
      (wegnerSevenVertex_re_im w).2] at him
    fin_cases u <;> fin_cases v <;>
      first | exact absurd h (by decide) | (fin_cases w <;> linarith)
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ⟨ht0, ht1⟩, hst⟩
    change (0 : ℝ) < (s : ℝ) at hs0; change (s : ℝ) < 1 at hs1
    change (0 : ℝ) < (t : ℝ) at ht0; change (t : ℝ) < 1 at ht1
    rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module] at hst
    have hre : (1 - (t : ℝ)) * (wegnerSevenVertex u').re + (t : ℝ) * (wegnerSevenVertex v').re =
        (1 - (s : ℝ)) * (wegnerSevenVertex u).re + (s : ℝ) * (wegnerSevenVertex v).re := by
      simpa using congrArg Complex.re hst
    have him : (1 - (t : ℝ)) * (wegnerSevenVertex u').im + (t : ℝ) * (wegnerSevenVertex v').im =
        (1 - (s : ℝ)) * (wegnerSevenVertex u).im + (s : ℝ) * (wegnerSevenVertex v).im := by
      simpa using congrArg Complex.im hst
    rw [(wegnerSevenVertex_re_im u).1, (wegnerSevenVertex_re_im v).1,
      (wegnerSevenVertex_re_im u').1, (wegnerSevenVertex_re_im v').1] at hre
    rw [(wegnerSevenVertex_re_im u).2, (wegnerSevenVertex_re_im v).2,
      (wegnerSevenVertex_re_im u').2, (wegnerSevenVertex_re_im v').2] at him
    fin_cases u <;> fin_cases v <;> first | exact absurd h (by decide) |
      (fin_cases u' <;> fin_cases v' <;>
        first | exact absurd h' (by decide) | exact hne (by decide) | linarith)

/-- Wegner's 7-vertex graph is topologically planar. -/
theorem isTopologicallyPlanar_wegnerSevenGraph : wegnerSevenGraph.IsTopologicallyPlanar :=
  isPlanarDrawing_wegnerSevenGraph.isTopologicallyPlanar

/-- Every vertex of `wegnerSevenGraph` has at most `3` neighbors. -/
theorem ncard_neighborSet_wegnerSevenGraph_le_three (v : Fin 7) :
    (wegnerSevenGraph.neighborSet v).ncard ≤ 3 := by
  rw [← coe_neighborFinset, Set.ncard_coe_finset]; fin_cases v <;> decide

/-- Two vertices in `wegnerSevenGraph` are distance-2 adjacent iff they are distinct. -/
theorem wegnerSevenGraph_distTwoAdj_iff (u v : Fin 7) :
    DistTwoAdj wegnerSevenGraph u v ↔ u ≠ v := by
  rw [distTwoAdj_def, adjSecondOrder_def]; fin_cases u <;> fin_cases v <;> decide

/-- The graph square `wegnerSevenGraph.graphPower 2` is the complete graph `⊤` on `Fin 7`. -/
theorem graphPower_two_wegnerSevenGraph : wegnerSevenGraph.graphPower 2 = ⊤ := by
  ext u v; rw [← distTwoAdj_iff_graphPower_two_adj, wegnerSevenGraph_distTwoAdj_iff, top_adj]

/-- Wegner's 7-vertex graph admits a distance-2 coloring with `7` colors. -/
theorem isDistTwoColorable_seven_wegnerSevenGraph : IsDistTwoColorable wegnerSevenGraph 7 :=
  ⟨id, fun _ _ h ↦ (wegnerSevenGraph_distTwoAdj_iff _ _).mp h⟩

/-- Wegner's 7-vertex graph does not admit a distance-2 coloring with `6` colors. -/
theorem not_isDistTwoColorable_six_wegnerSevenGraph : ¬ IsDistTwoColorable wegnerSevenGraph 6 := by
  rintro ⟨c, hc⟩
  have hinj : Injective c := fun u v huv ↦
    by_contra fun hne ↦ hc ((wegnerSevenGraph_distTwoAdj_iff u v).mpr hne) huv
  have hcard := Fintype.card_le_of_injective c hinj; simp at hcard

/-- The chromatic number of `wegnerSevenGraph.graphPower 2` is `7`. -/
theorem chromaticNumber_graphPower_two_wegnerSevenGraph :
    (wegnerSevenGraph.graphPower 2).chromaticNumber = 7 := by
  rw [graphPower_two_wegnerSevenGraph, chromaticNumber_top, Fintype.card_fin]; rfl

end WegnerSevenGraph

end Papers.arxiv_2511_09391

end
