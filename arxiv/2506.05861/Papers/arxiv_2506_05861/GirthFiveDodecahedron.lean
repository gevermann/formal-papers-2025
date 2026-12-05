module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Papers.arxiv_2506_05861.GirthFiveCorona

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outer `5`-Cycles and Petersen/Dodecahedron Identification (`arXiv:2506.05861v1`)

This module formalizes the outer `5`-cycle construction around consecutive corona `2`-paths and the
final graph identifications with the Petersen graph (`X₁`) and the dodecahedron (`X₇`) for Krystal
Guo and Gordon F. Royle, *"Cubic graphs with no eigenvalues in the interval (-2,0)"*
(`arXiv:2506.05861v1`, `girth5X.tex:392-408`, `\label{fig:x7analysis}`, `\label{fig:xy}`).

## Main declarations

- `Papers.«arxiv-2506.05861».girth5Pendant_eq_of_adj`,
  `Papers.«arxiv-2506.05861».outerFiveCycle`,
  `Papers.«arxiv-2506.05861».outerFiveCycle_injective`,
  `Papers.«arxiv-2506.05861».outerFiveCycle_adj`: outer `5`-cycle `(u_i, u_{i+1}, v_{i+1}, w, v_i)`
  and explicit identification of its five pendant neighbors.
- `Papers.«arxiv-2506.05861».girth5StarProfile_eq_zero_imp`,
  `Papers.«arxiv-2506.05861».exists_common_neighbor_notMem_corona_of_consec_one`: local corona
  profile extractors for `s_i = 0` and `c_i = 1`.
- `Papers.«arxiv-2506.05861».nonempty_iso_petersenGraph_of_starProfile_eq_two`: identification of a
  connected cubic girth-`≥ 5` graph having an `X₁` `5`-cycle with `SimpleGraph.petersenGraph`.
- `Papers.«arxiv-2506.05861».nonempty_iso_dodecahedronGraph_of_forall_x7`: identification of a
  connected cubic girth-`≥ 5` graph in which every `5`-cycle has profile `X₇` with
  `SimpleGraph.dodecahedronGraph`.

## Source correspondence

- `girth5X.tex` (`392-398`): `nonempty_iso_petersenGraph_of_starProfile_eq_two`.
- `girth5X.tex` (`399-408`, `\label{fig:x7analysis}`, `\label{fig:xy}`): `outerFiveCycle`,
  `nonempty_iso_dodecahedronGraph_of_forall_x7`.

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

/-! ### 1. Outer `5`-Cycle Construction and Pendant Identification -/

section OuterFiveCycle

/-- Uniqueness characterization of `girth5Pendant`: any neighbor `z` of `u t` distinct from
`u (t - 1)` and `u (t + 1)` equals `girth5Pendant G hreg u hu_inj hu_adj t`. -/
theorem girth5Pendant_eq_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {u : ZMod 5 → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (t : ZMod 5) {z : V} (hadj : G.Adj (u t) z) (hprev : z ≠ u (t - 1))
    (hnext : z ≠ u (t + 1)) :
    girth5Pendant G hreg u hu_inj hu_adj t = z :=
  (existsUnique_thirdNeighbor hreg (by decide) u hu_inj hu_adj t).unique
    ⟨thirdNeighbor_adj hreg (by decide) hu_inj hu_adj t,
     thirdNeighbor_ne_prev hreg (by decide) hu_inj hu_adj t,
     thirdNeighbor_ne_next hreg (by decide) hu_inj hu_adj t⟩
    ⟨hadj, hprev, hnext⟩

/-- The outer `5`-cycle `(u i, u (i + 1), v (i + 1), w, v i)` formed by consecutive cycle vertices
`u i, u (i + 1)`, their pendants `v i, v (i + 1)`, and a common neighbor `w` outside the corona
(`girth5X.tex:403`, `\label{fig:x7analysis}`). -/
def outerFiveCycle {V : Type*} (u v : ZMod 5 → V) (i : ZMod 5) (w : V) (t : ZMod 5) : V :=
  ![u i, u (i + 1), v (i + 1), w, v i] ⟨t.val, ZMod.val_lt t⟩

/-- Definitional expansion of `outerFiveCycle`. -/
theorem outerFiveCycle_def {V : Type*} (u v : ZMod 5 → V) (i : ZMod 5) (w : V) (t : ZMod 5) :
    outerFiveCycle u v i w t = ![u i, u (i + 1), v (i + 1), w, v i] ⟨t.val, ZMod.val_lt t⟩ := rfl

/-- Evaluation of `outerFiveCycle` at `0`. -/
@[simp] theorem outerFiveCycle_zero {V : Type*} (u v : ZMod 5 → V) (i : ZMod 5) (w : V) :
    outerFiveCycle u v i w 0 = u i := rfl

/-- Evaluation of `outerFiveCycle` at `1`. -/
@[simp] theorem outerFiveCycle_one {V : Type*} (u v : ZMod 5 → V) (i : ZMod 5) (w : V) :
    outerFiveCycle u v i w 1 = u (i + 1) := rfl

/-- Evaluation of `outerFiveCycle` at `2`. -/
@[simp] theorem outerFiveCycle_two {V : Type*} (u v : ZMod 5 → V) (i : ZMod 5) (w : V) :
    outerFiveCycle u v i w 2 = v (i + 1) := rfl

/-- Evaluation of `outerFiveCycle` at `3`. -/
@[simp] theorem outerFiveCycle_three {V : Type*} (u v : ZMod 5 → V) (i : ZMod 5) (w : V) :
    outerFiveCycle u v i w 3 = w := rfl

/-- Evaluation of `outerFiveCycle` at `4`. -/
@[simp] theorem outerFiveCycle_four {V : Type*} (u v : ZMod 5 → V) (i : ZMod 5) (w : V) :
    outerFiveCycle u v i w 4 = v i := rfl

/-- When `(5 : ℕ∞) ≤ G.egirth` and `w ∉ S`, `outerFiveCycle` is injective. -/
theorem outerFiveCycle_injective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (i : ZMod 5) {w : V}
    (hw : w ∉ girth5CoronaVerts G hreg u hu_inj hu_adj) :
    Function.Injective (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w) := by
  let v := girth5Pendant G hreg u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj
  have hv_out : ∀ k : ZMod 5, v k ∉ Set.range u :=
    thirdNeighbor_notMem_range_of_egirth hreg (by decide) hg5 hu_inj hu_adj
  have huS : ∀ k, u k ∈ girth5CoronaVerts G hreg u hu_inj hu_adj := fun k ↦
    (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr (Or.inl ⟨k, rfl⟩)
  have hvS : ∀ k, v k ∈ girth5CoronaVerts G hreg u hu_inj hu_adj := fun k ↦
    (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr (Or.inr ⟨k, rfl⟩)
  have hne1 : i ≠ i + 1 := (by decide : ∀ a : ZMod 5, a ≠ a + 1) i
  have h5 : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  intro a b hab
  rcases h5 a with rfl | rfl | rfl | rfl | rfl <;>
    rcases h5 b with rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [outerFiveCycle_zero, outerFiveCycle_one, outerFiveCycle_two,
      outerFiveCycle_three, outerFiveCycle_four] at hab
  all_goals first
    | rfl
    | exact (hne1 (hu_inj hab)).elim
    | exact (hne1 (hu_inj hab.symm)).elim
    | exact (hne1 (hv_inj hab)).elim
    | exact (hne1 (hv_inj hab.symm)).elim
    | exact (hv_out _ ⟨_, hab⟩).elim
    | exact (hv_out _ ⟨_, hab.symm⟩).elim
    | exact (hw (hab ▸ huS _)).elim
    | exact (hw (hab ▸ hvS _)).elim

/-- When `w` is adjacent to both `v i` and `v (i + 1)`, `outerFiveCycle` forms a `5`-cycle in `G`.
-/
theorem outerFiveCycle_adj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (i : ZMod 5) {w : V}
    (hvi : G.Adj (girth5Pendant G hreg u hu_inj hu_adj i) w)
    (hvi1 : G.Adj (girth5Pendant G hreg u hu_inj hu_adj (i + 1)) w) (t : ZMod 5) :
    G.Adj (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w t)
      (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w (t + 1)) := by
  fin_cases t
  · exact hu_adj i
  · exact thirdNeighbor_adj hreg (by decide) hu_inj hu_adj (i + 1)
  · exact hvi1
  · exact hvi.symm
  · exact (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj i).symm

/-- Pendant at index `0` of `outerFiveCycle` is `u (i - 1)`. -/
theorem outerFiveCycle_pendant_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hg5 : (5 : ℕ∞) ≤ G.egirth)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (i : ZMod 5) {w : V}
    (hu'_inj : Function.Injective (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w))
    (hu'_adj : ∀ t : ZMod 5, G.Adj (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w t)
      (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w (t + 1))) :
    girth5Pendant G hreg _ hu'_inj hu'_adj 0 = u (i - 1) := by
  refine girth5Pendant_eq_of_adj hreg hu'_inj hu'_adj 0 ?_ ?_ ?_
  · simpa [sub_add_cancel] using (hu_adj (i - 1)).symm
  · intro h
    exact thirdNeighbor_notMem_range_of_egirth hreg (by decide) hg5 hu_inj hu_adj i ⟨i - 1, h⟩
  · exact hu_inj.ne ((by decide : ∀ a : ZMod 5, a - 1 ≠ a + 1) i)

/-- Pendant at index `1` of `outerFiveCycle` is `u (i + 2)`. -/
theorem outerFiveCycle_pendant_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hg5 : (5 : ℕ∞) ≤ G.egirth)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (i : ZMod 5) {w : V}
    (hu'_inj : Function.Injective (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w))
    (hu'_adj : ∀ t : ZMod 5, G.Adj (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w t)
      (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w (t + 1))) :
    girth5Pendant G hreg _ hu'_inj hu'_adj 1 = u (i + 2) := by
  refine girth5Pendant_eq_of_adj hreg hu'_inj hu'_adj 1 ?_ ?_ ?_
  · simpa [(by decide : ∀ a : ZMod 5, a + 1 + 1 = a + 2) i] using hu_adj (i + 1)
  · exact hu_inj.ne ((by decide : ∀ a : ZMod 5, a + 2 ≠ a) i)
  · intro h
    exact thirdNeighbor_notMem_range_of_egirth hreg (by decide) hg5 hu_inj hu_adj (i + 1)
      ⟨i + 2, h⟩

/-- Pendant at index `2` of `outerFiveCycle` (`v (i + 1)`'s third neighbor outside
`{u (i + 1), w}`). -/
theorem outerFiveCycle_pendant_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {u : ZMod 5 → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (i : ZMod 5) {w z : V}
    (hu'_inj : Function.Injective (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w))
    (hu'_adj : ∀ t : ZMod 5, G.Adj (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w t)
      (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w (t + 1)))
    (hadj : G.Adj (girth5Pendant G hreg u hu_inj hu_adj (i + 1)) z)
    (hne_u : z ≠ u (i + 1)) (hne_w : z ≠ w) :
    girth5Pendant G hreg _ hu'_inj hu'_adj 2 = z :=
  girth5Pendant_eq_of_adj hreg hu'_inj hu'_adj 2 hadj hne_u hne_w

/-- Pendant at index `3` of `outerFiveCycle` (`w`'s third neighbor outside `{v (i + 1), v i}`). -/
theorem outerFiveCycle_pendant_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {u : ZMod 5 → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (i : ZMod 5) {w z : V}
    (hu'_inj : Function.Injective (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w))
    (hu'_adj : ∀ t : ZMod 5, G.Adj (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w t)
      (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w (t + 1)))
    (hadj : G.Adj w z) (hne1 : z ≠ girth5Pendant G hreg u hu_inj hu_adj (i + 1))
    (hne0 : z ≠ girth5Pendant G hreg u hu_inj hu_adj i) :
    girth5Pendant G hreg _ hu'_inj hu'_adj 3 = z :=
  girth5Pendant_eq_of_adj hreg hu'_inj hu'_adj 3 hadj hne1 hne0

/-- Pendant at index `4` of `outerFiveCycle` (`v i`'s third neighbor outside `{w, u i}`). -/
theorem outerFiveCycle_pendant_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {u : ZMod 5 → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (i : ZMod 5) {w z : V}
    (hu'_inj : Function.Injective (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w))
    (hu'_adj : ∀ t : ZMod 5, G.Adj (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w t)
      (outerFiveCycle u (girth5Pendant G hreg u hu_inj hu_adj) i w (t + 1)))
    (hadj : G.Adj (girth5Pendant G hreg u hu_inj hu_adj i) z)
    (hne_w : z ≠ w) (hne_u : z ≠ u i) :
    girth5Pendant G hreg _ hu'_inj hu'_adj 4 = z :=
  girth5Pendant_eq_of_adj hreg hu'_inj hu'_adj 4 hadj hne_w hne_u

/-- When `(5 : ℕ∞) ≤ G.egirth` and `girth5StarProfile ... i = 0`, the pendants `v i` and `v (i + 2)`
are neither adjacent nor share a common neighbor. -/
theorem girth5StarProfile_eq_zero_imp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) {i : ZMod 5}
    (hs : girth5StarProfile G hreg u hu_inj hu_adj i = 0) :
    ¬ G.Adj (girth5Pendant G hreg u hu_inj hu_adj i)
        (girth5Pendant G hreg u hu_inj hu_adj (i + 2)) ∧
      ∀ z : V, ¬ (G.Adj (girth5Pendant G hreg u hu_inj hu_adj i) z ∧
        G.Adj (girth5Pendant G hreg u hu_inj hu_adj (i + 2)) z) := by
  let v := girth5Pendant G hreg u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj
  rw [girth5StarProfile_def] at hs
  split_ifs at hs with hadj hcard1
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)
  · refine ⟨hadj, fun z ⟨hz1, hz2⟩ ↦ hcard1 ?_⟩
    have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5
      (hv_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 2) i))
    have hpos := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hz1, (G.mem_neighborFinset _ _).mpr hz2⟩⟩
    dsimp only [v] at hle; omega

/-- When `(5 : ℕ∞) ≤ G.egirth`, `c i = 1`, and `¬ (s (i + 3) = 2 ∧ s (i + 1) = 2)`, `v i` and
`v (i + 1)` have a unique common neighbor outside `S`. -/
theorem exists_common_neighbor_notMem_corona_of_consec_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) {i : ZMod 5}
    (hc : girth5ConsecProfile G hreg u hu_inj hu_adj i = 1)
    (hns : ¬ (girth5StarProfile G hreg u hu_inj hu_adj (i + 3) = 2 ∧
      girth5StarProfile G hreg u hu_inj hu_adj (i + 1) = 2)) :
    ∃ w ∉ girth5CoronaVerts G hreg u hu_inj hu_adj,
      G.Adj (girth5Pendant G hreg u hu_inj hu_adj i) w ∧
      G.Adj (girth5Pendant G hreg u hu_inj hu_adj (i + 1)) w := by
  rw [girth5ConsecProfile_def] at hc
  split_ifs at hc with hcard1
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    have hwm := Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hwm
    refine ⟨w, fun hwS ↦ hns ?_, hwm.1, hwm.2⟩
    rcases (mem_girth5CoronaVerts G hreg u hu_inj hu_adj w).mp hwS with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ((commonNeighbor_thirdNeighbor_imp_of_five_le_egirth (g := 5) hreg (by decide) hg5
        hu_inj hu_adj ((by decide : ∀ a : ZMod 5, a ≠ a + 1) i) hwm.1 hwm.2).1 ⟨m, rfl⟩).elim
    · rcases adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hwm.1 with hm1 | hm1 <;>
      rcases adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hwm.2 with hm2 | hm2
      · exact ((by decide : ∀ a m : ZMod 5, m = a + 2 → m ≠ a + 1 + 2) i m hm1 hm2).elim
      · exact ((by decide : ∀ a m : ZMod 5, m = a + 2 → a + 1 ≠ m + 2) i m hm1 hm2).elim
      · have hmk : m = i + 3 := (by decide : ∀ a m : ZMod 5, a = m + 2 → m = a + 3) i m hm1
        subst hmk
        exact ⟨(girth5StarProfile_eq_two_iff hreg hu_inj hu_adj (i + 3)).mpr
          (by rw [(by decide : ∀ a : ZMod 5, a + 3 + 2 = a) i]; exact hwm.1.symm),
          (girth5StarProfile_eq_two_iff hreg hu_inj hu_adj (i + 1)).mpr
          (by rw [(by decide : ∀ a : ZMod 5, a + 1 + 2 = a + 3) i]; exact hwm.2)⟩
      · exact ((by decide : ∀ a m : ZMod 5, a = m + 2 → a + 1 ≠ m + 2) i m hm1 hm2).elim
  · exact absurd hc (by decide)

end OuterFiveCycle

/-! ### 2. Petersen Graph Identification (`X₁`) -/

section PetersenIso

/-- If a connected cubic graph `G` with `(5 : ℕ∞) ≤ G.egirth` contains a `5`-cycle `u` whose star
profile is `fun _ ↦ 2` (`X₁`), then `G` is isomorphic to `SimpleGraph.petersenGraph`
(`girth5X.tex:397-398`). -/
theorem nonempty_iso_petersenGraph_of_starProfile_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hconn : G.Connected) (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (hs : girth5StarProfile G hreg u hu_inj hu_adj = fun _ ↦ 2) :
    Nonempty (G ≃g SimpleGraph.petersenGraph) := by
  let v := girth5Pendant G hreg u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj
  have hv_out : ∀ i : ZMod 5, v i ∉ Set.range u :=
    thirdNeighbor_notMem_range_of_egirth hreg (by decide) hg5 hu_inj hu_adj
  have hcast_inj : ∀ a b : Fin 5, (a.val : ZMod 5) = b.val → a = b := by decide
  have hadd1 : ∀ x : Fin 5, (((x + 1 : Fin 5).val : ℕ) : ZMod 5) = (x.val : ZMod 5) + 1 := by decide
  have hadd2 : ∀ x : Fin 5, (((x + 2 : Fin 5).val : ℕ) : ZMod 5) = (x.val : ZMod 5) + 2 := by decide
  have hs2 : ∀ i : ZMod 5, G.Adj (v i) (v (i + 2)) := fun i ↦
    (girth5StarProfile_eq_two_iff hreg hu_inj hu_adj i).mp (congrFun hs i)
  let f : Fin 5 × Bool → V
    | (a, false) => u a.val
    | (a, true) => v a.val
  have hf_inj : Function.Injective f := by
    rintro ⟨a, false | true⟩ ⟨b, false | true⟩ h <;> dsimp only [f] at h
    · exact Prod.ext (hcast_inj a b (hu_inj h)) rfl
    · exact (hv_out b.val ⟨a.val, h⟩).elim
    · exact (hv_out a.val ⟨b.val, h.symm⟩).elim
    · exact Prod.ext (hcast_inj a b (hv_inj h)) rfl
  have hf_hom : ∀ x y : Fin 5 × Bool, SimpleGraph.petersenGraph.Adj x y → G.Adj (f x) (f y) := by
    rintro ⟨a, false | true⟩ ⟨b, false | true⟩ hadj <;>
      simp only [SimpleGraph.petersenGraph_adj] at hadj <;> dsimp only [f]
    · rcases hadj with rfl | rfl
      · rw [hadd1]; exact hu_adj a.val
      · rw [hadd1]; exact (hu_adj b.val).symm
    · subst hadj; exact thirdNeighbor_adj hreg (by decide) hu_inj hu_adj a.val
    · subst hadj; exact (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj a.val).symm
    · rcases hadj with rfl | rfl
      · rw [hadd2]; exact hs2 a.val
      · rw [hadd2]; exact (hs2 b.val).symm
  obtain ⟨iso⟩ := nonempty_iso_of_hom_injective_of_isRegularOfDegree
    SimpleGraph.isRegularOfDegree_petersenGraph hreg hconn f hf_inj hf_hom
  exact ⟨iso.symm⟩

end PetersenIso

/-! ### 3. Dodecahedron Identification (`X₇` on Every `5`-Cycle) -/

section DodecahedronIso

private def dodTag (k : Fin 20) : Fin 4 × ZMod 5 :=
  if k.val < 10 then
    if k.val % 2 = 0 then (0, (k.val / 2 : ℕ)) else (2, (k.val / 2 : ℕ))
  else
    let r := k.val - 10
    if r % 2 = 0 then (1, (r / 2 : ℕ)) else (3, (r / 2 : ℕ))

private lemma dodTag_injective : Function.Injective dodTag := by decide

private lemma dodDirAdj_dodTag (a b : Fin 20) (h : SimpleGraph.dodDirAdj a b = true) :
    ((dodTag a).1 = 0 ∧ dodTag b = (2, (dodTag a).2)) ∨
    ((dodTag a).1 = 2 ∧ dodTag b = (0, (dodTag a).2 + 1)) ∨
    ((dodTag a).1 = 0 ∧ dodTag b = (1, (dodTag a).2)) ∨
    ((dodTag a).1 = 2 ∧ dodTag b = (3, (dodTag a).2)) ∨
    ((dodTag a).1 = 1 ∧ dodTag b = (1, (dodTag a).2 + 1)) ∨
    ((dodTag a).1 = 3 ∧ dodTag b = (3, (dodTag a).2 + 1)) := by
  decide +revert

/-- If `G` is a connected cubic graph with `(5 : ℕ∞) ≤ G.egirth`, contains a `5`-cycle `u`, and
every `5`-cycle in `G` has profile `X₇` (`c = 1` and `s = 0`), then `G` is isomorphic to
`SimpleGraph.dodecahedronGraph` (`girth5X.tex:399-408`, `\label{fig:x7analysis}`, `\label{fig:xy}`).
-/
theorem nonempty_iso_dodecahedronGraph_of_forall_x7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hconn : G.Connected) (hg5 : (5 : ℕ∞) ≤ G.egirth)
    (hall : ∀ (u' : ZMod 5 → V) (hu'_inj : Function.Injective u')
      (hu'_adj : ∀ t : ZMod 5, G.Adj (u' t) (u' (t + 1))),
      girth5ConsecProfile G hreg u' hu'_inj hu'_adj = (fun _ ↦ 1) ∧
      girth5StarProfile G hreg u' hu'_inj hu'_adj = (fun _ ↦ 0))
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    Nonempty (G ≃g SimpleGraph.dodecahedronGraph) := by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg5
  let v := girth5Pendant G hreg u hu_inj hu_adj
  let S := girth5CoronaVerts G hreg u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj
  have hv_out : ∀ i : ZMod 5, v i ∉ Set.range u :=
    thirdNeighbor_notMem_range_of_egirth hreg (by decide) hg5 hu_inj hu_adj
  have huS : ∀ i, u i ∈ S := fun i ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inl ⟨i, rfl⟩)
  have hvS : ∀ i, v i ∈ S := fun i ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inr ⟨i, rfl⟩)
  obtain ⟨hc0, hs0⟩ := hall u hu_inj hu_adj
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice fun i : ZMod 5 ↦
    exists_common_neighbor_notMem_corona_of_consec_one hreg hg5 hu_inj hu_adj (congrFun hc0 i)
      (by simp [hs0])
  have hm_notS : ∀ i, m i ∉ S := fun i ↦ (hm i).1
  have hm_adj0 : ∀ i, G.Adj (v i) (m i) := fun i ↦ (hm i).2.1
  have hm_adj1 : ∀ i, G.Adj (v (i + 1)) (m i) := fun i ↦ (hm i).2.2
  have hm_inj : Function.Injective m := fun i j hij ↦ by
    by_contra hne
    have h4deg : ∀ a : ZMod 5, m a = m (a + 2) → False := fun a hma ↦ by
      have ha3 : G.Adj (v (a + 3)) (m (a + 2)) := by
        simpa [(by decide : ∀ x : ZMod 5, x + 2 + 1 = x + 3) a] using hm_adj1 (a + 2)
      have hsub : ({a, a + 1, a + 2, a + 3} : Finset (ZMod 5)).image v ⊆
          G.neighborFinset (m a) := fun x hx ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with h | h | h | h <;> rw [h]
        exacts [(hm_adj0 a).symm, (hm_adj1 a).symm, (hma.symm ▸ hm_adj0 (a + 2)).symm,
          (hma.symm ▸ ha3).symm]
      have hcard4 : ({a, a + 1, a + 2, a + 3} : Finset (ZMod 5)).card = 4 :=
        (by decide : ∀ x : ZMod 5, ({x, x + 1, x + 2, x + 3} : Finset (ZMod 5)).card = 4) a
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hv_inj, hcard4, G.card_neighborFinset_eq_degree,
        hreg (m a)] at hle
      omega
    have h1consec : ∀ a : ZMod 5, m a = m (a + 1) → False := fun a hma ↦ by
      have ha2 : G.Adj (v (a + 2)) (m (a + 1)) := by
        simpa [(by decide : ∀ x : ZMod 5, x + 1 + 1 = x + 2) a] using hm_adj1 (a + 1)
      exact (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj (congrFun hs0 a)).2 (m a)
        ⟨hm_adj0 a, hma.symm ▸ ha2⟩
    rcases (by decide : ∀ a b : ZMod 5, a ≠ b →
        (b = a + 1 ∨ a = b + 1) ∨ (b = a + 2 ∨ a = b + 2)) i j hne with
      (rfl | rfl) | (rfl | rfl)
    exacts [h1consec i hij, h1consec j hij.symm, h4deg i hij, h4deg j hij.symm]
  have hnb_v : ∀ i : ZMod 5, G.neighborFinset (v i) = {u i, m (i - 1), m i} := fun i ↦
    neighborFinset_eq_of_three_adj hreg (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj i).symm
      (by simpa [sub_add_cancel] using hm_adj1 (i - 1)) (hm_adj0 i)
      (fun h ↦ hm_notS (i - 1) (h ▸ huS i)) (fun h ↦ hm_notS i (h ▸ huS i))
      (hm_inj.ne ((by decide : ∀ a : ZMod 5, a - 1 ≠ a) i))
  have hu'_inj : ∀ i, Function.Injective (outerFiveCycle u v i (m i)) := fun i ↦
    outerFiveCycle_injective hreg hg5 hu_inj hu_adj i (hm_notS i)
  have hu'_adj : ∀ i t, G.Adj (outerFiveCycle u v i (m i) t)
      (outerFiveCycle u v i (m i) (t + 1)) := fun i ↦
    outerFiveCycle_adj hreg hu_inj hu_adj i (hm_adj0 i) (hm_adj1 i)
  have hv'2 : ∀ i, girth5Pendant G hreg _ (hu'_inj i) (hu'_adj i) 2 = m (i + 1) := fun i ↦
    outerFiveCycle_pendant_two hreg hu_inj hu_adj i (hu'_inj i) (hu'_adj i) (hm_adj0 (i + 1))
      (fun h ↦ hm_notS (i + 1) (h ▸ huS (i + 1)))
      (hm_inj.ne ((by decide : ∀ a : ZMod 5, a + 1 ≠ a) i))
  have hv'4 : ∀ i, girth5Pendant G hreg _ (hu'_inj i) (hu'_adj i) 4 = m (i - 1) := fun i ↦
    outerFiveCycle_pendant_four hreg hu_inj hu_adj i (hu'_inj i) (hu'_adj i)
      (by simpa [sub_add_cancel] using hm_adj1 (i - 1))
      (hm_inj.ne ((by decide : ∀ a : ZMod 5, a - 1 ≠ a) i))
      (fun h ↦ hm_notS (i - 1) (h ▸ huS i))
  have hm_star : ∀ i, ¬ G.Adj (m (i + 1)) (m (i - 1)) ∧
      ∀ z : V, ¬ (G.Adj (m (i + 1)) z ∧ G.Adj (m (i - 1)) z) := fun i ↦ by
    have hs' := girth5StarProfile_eq_zero_imp hreg hg5 (hu'_inj i) (hu'_adj i)
      (congrFun (hall _ (hu'_inj i) (hu'_adj i)).2 2)
    simpa [show (2 : ZMod 5) + 2 = 4 by decide, hv'2 i, hv'4 i] using hs'
  have hm_consec_nadj : ∀ i, ¬ G.Adj (m i) (m (i + 1)) := fun i hadj ↦
    not_adj_of_common_neighbor_of_four_le_egirth hg4 (hm_adj1 i).symm (hm_adj0 (i + 1)) hadj.symm
  have hm_indep : ∀ i j, ¬ G.Adj (m i) (m j) := fun i j hadj ↦ by
    rcases (by decide : ∀ a b : ZMod 5, a = b ∨ (b = a + 1 ∨ a = b + 1) ∨
        (b = (a + 1) + 1 ∨ a = (b + 1) + 1)) i j with
      rfl | (rfl | rfl) | (rfl | rfl)
    · exact hadj.ne rfl
    · exact hm_consec_nadj i hadj
    · exact hm_consec_nadj j hadj.symm
    · exact (hm_star (i + 1)).1 (by simpa [add_sub_cancel_right] using hadj.symm)
    · exact (hm_star (j + 1)).1 (by simpa [add_sub_cancel_right] using hadj)
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice fun i : ZMod 5 ↦
    (existsUnique_thirdNeighbor_of_two_adj hreg (hm_adj0 i).symm (hm_adj1 i).symm
      (hv_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 1) i))).exists
  have hw_adj_m : ∀ i, G.Adj (m i) (w i) := fun i ↦ (hw i).1
  have hw_ne_v0 : ∀ i, w i ≠ v i := fun i ↦ (hw i).2.1
  have hw_ne_v1 : ∀ i, w i ≠ v (i + 1) := fun i ↦ (hw i).2.2
  have hnb_m : ∀ i, G.neighborFinset (m i) = {v i, v (i + 1), w i} := fun i ↦
    neighborFinset_eq_of_three_adj hreg (hm_adj0 i).symm (hm_adj1 i).symm (hw_adj_m i)
      (hv_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 1) i)) (hw_ne_v0 i).symm (hw_ne_v1 i).symm
  have hw_ne_m : ∀ i j, w i ≠ m j := fun i j h ↦ hm_indep i j (h ▸ hw_adj_m i)
  have hw_ne_u : ∀ i j, w i ≠ u j := fun i j h ↦ by
    have hmem := (cycle5_neighborFinset_eq hreg hu_inj hu_adj j) ▸
      (G.mem_neighborFinset (u j) (m i)).mpr (h ▸ (hw_adj_m i).symm)
    rcases Finset.mem_insert.mp hmem with hm1 | hm1
    · exact hm_notS i (hm1 ▸ huS _)
    · rcases Finset.mem_insert.mp hm1 with hm2 | hm2
      exacts [hm_notS i (hm2 ▸ huS _), hm_notS i (Finset.mem_singleton.mp hm2 ▸ hvS _)]
  have hw_nadj_v : ∀ i j, ¬ G.Adj (v j) (w i) := fun i j hadj ↦ by
    have hmem := (hnb_v j) ▸ (G.mem_neighborFinset (v j) (w i)).mpr hadj
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hw_ne_u i j h
    · rcases Finset.mem_insert.mp h with h | h
      exacts [hw_ne_m i (j - 1) h, hw_ne_m i j (Finset.mem_singleton.mp h)]
  have hw_ne_v : ∀ i j, w i ≠ v j := fun i j h ↦ by
    have hmem := (hnb_v j) ▸ (G.mem_neighborFinset (v j) (m i)).mpr (h ▸ (hw_adj_m i).symm)
    rcases Finset.mem_insert.mp hmem with hm1 | hm1
    · exact hm_notS i (hm1 ▸ huS j)
    · rcases Finset.mem_insert.mp hm1 with hm2 | hm2
      · have hij := hm_inj hm2
        exact hw_ne_v1 i (by simpa [hij, sub_add_cancel] using h)
      · exact hw_ne_v0 i (hm_inj (Finset.mem_singleton.mp hm2) ▸ h)
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    by_contra hne
    rcases (by decide : ∀ a b : ZMod 5, a ≠ b →
        (b = a + 1 ∨ a = b + 1) ∨ (b = (a + 1) + 1 ∨ a = (b + 1) + 1)) i j hne with
      (rfl | rfl) | (rfl | rfl)
    · have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5
        (hm_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 1) i))
      have hgt : 1 < (G.neighborFinset (m i) ∩ G.neighborFinset (m (i + 1))).card :=
        Finset.one_lt_card.mpr ⟨v (i + 1), Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr (hm_adj1 i).symm,
           (G.mem_neighborFinset _ _).mpr (hm_adj0 (i + 1)).symm⟩,
          w i, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hw_adj_m i),
           (G.mem_neighborFinset _ _).mpr (hij ▸ hw_adj_m (i + 1))⟩,
          (hw_ne_v i (i + 1)).symm⟩
      omega
    · have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5
        (hm_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 1) j))
      have hgt : 1 < (G.neighborFinset (m j) ∩ G.neighborFinset (m (j + 1))).card :=
        Finset.one_lt_card.mpr ⟨v (j + 1), Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr (hm_adj1 j).symm,
           (G.mem_neighborFinset _ _).mpr (hm_adj0 (j + 1)).symm⟩,
          w j, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hw_adj_m j),
           (G.mem_neighborFinset _ _).mpr (hij.symm ▸ hw_adj_m (j + 1))⟩,
          (hw_ne_v j (j + 1)).symm⟩
      omega
    · exact (hm_star (i + 1)).2 (w i)
        ⟨hij ▸ hw_adj_m ((i + 1) + 1), by simpa [add_sub_cancel_right] using hw_adj_m i⟩
    · exact (hm_star (j + 1)).2 (w j)
        ⟨hij.symm ▸ hw_adj_m ((j + 1) + 1), by simpa [add_sub_cancel_right] using hw_adj_m j⟩
  have hv'3 : ∀ i, girth5Pendant G hreg _ (hu'_inj i) (hu'_adj i) 3 = w i := fun i ↦
    outerFiveCycle_pendant_three hreg hu_inj hu_adj i (hu'_inj i) (hu'_adj i)
      (hw_adj_m i) (hw_ne_v1 i) (hw_ne_v0 i)
  have hw_adj : ∀ i : ZMod 5, G.Adj (w i) (w (i + 1)) := fun i ↦ by
    have hc' := congrFun (hall _ (hu'_inj i) (hu'_adj i)).1 2
    rw [girth5ConsecProfile_def] at hc'
    split_ifs at hc' with hcard1
    · rw [show (2 : ZMod 5) + 1 = 3 by decide, hv'2 i, hv'3 i] at hcard1
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      have hzm := Finset.mem_inter.mp (hz ▸ Finset.mem_singleton_self z)
      have hz_nb : z ∈ ({v (i + 1), v (i + 1 + 1), w (i + 1)} : Finset V) :=
        hnb_m (i + 1) ▸ hzm.1
      have hwz : G.Adj (w i) z := (G.mem_neighborFinset _ _).mp hzm.2
      rcases Finset.mem_insert.mp hz_nb with rfl | hrest
      · exact (hw_nadj_v i (i + 1) hwz.symm).elim
      · rcases Finset.mem_insert.mp hrest with rfl | hrest
        · exact (hw_nadj_v i (i + 1 + 1) hwz.symm).elim
        · exact Finset.mem_singleton.mp hrest ▸ hwz
    · exact absurd hc' (by decide)
  let layer : Fin 4 × ZMod 5 → V := fun ⟨t, q⟩ ↦
    match t with | 0 => v q | 1 => u q | 2 => m q | 3 => w q
  have hlayer_inj : Function.Injective layer := by
    rintro ⟨t₁, q₁⟩ ⟨t₂, q₂⟩ h
    fin_cases t₁ <;> fin_cases t₂ <;> dsimp only [layer] at h
    all_goals first
      | exact Prod.ext rfl (hv_inj h)
      | exact Prod.ext rfl (hu_inj h)
      | exact Prod.ext rfl (hm_inj h)
      | exact Prod.ext rfl (hw_inj h)
      | exact (hv_out q₁ ⟨q₂, h.symm⟩).elim
      | exact (hv_out q₂ ⟨q₁, h⟩).elim
      | exact (hm_notS q₂ (h ▸ hvS q₁)).elim
      | exact (hm_notS q₁ (h.symm ▸ hvS q₂)).elim
      | exact (hm_notS q₂ (h ▸ huS q₁)).elim
      | exact (hm_notS q₁ (h.symm ▸ huS q₂)).elim
      | exact (hw_ne_v q₂ q₁ h.symm).elim
      | exact (hw_ne_v q₁ q₂ h).elim
      | exact (hw_ne_u q₂ q₁ h.symm).elim
      | exact (hw_ne_u q₁ q₂ h).elim
      | exact (hw_ne_m q₂ q₁ h.symm).elim
      | exact (hw_ne_m q₁ q₂ h).elim
  let dodMap : Fin 20 → V := fun k ↦ layer (dodTag k)
  have hdod_dir : ∀ a b : Fin 20, SimpleGraph.dodDirAdj a b = true →
      G.Adj (dodMap a) (dodMap b) := fun a b h ↦ by
    rcases dodDirAdj_dodTag a b h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
      ⟨ha, hb⟩
    · dsimp only [dodMap]; rw [hb, ← Prod.eta (dodTag a), ha]; exact hm_adj0 _
    · dsimp only [dodMap]; rw [hb, ← Prod.eta (dodTag a), ha]; exact (hm_adj1 _).symm
    · dsimp only [dodMap]; rw [hb, ← Prod.eta (dodTag a), ha]
      exact (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj _).symm
    · dsimp only [dodMap]; rw [hb, ← Prod.eta (dodTag a), ha]; exact hw_adj_m _
    · dsimp only [dodMap]; rw [hb, ← Prod.eta (dodTag a), ha]; exact hu_adj _
    · dsimp only [dodMap]; rw [hb, ← Prod.eta (dodTag a), ha]; exact hw_adj _
  have hdod_hom : ∀ a b : Fin 20, SimpleGraph.dodecahedronGraph.Adj a b →
      G.Adj (dodMap a) (dodMap b) := fun a b hab ↦
    hab.2.elim (hdod_dir a b) fun h ↦ (hdod_dir b a h).symm
  obtain ⟨iso⟩ := nonempty_iso_of_hom_injective_of_isRegularOfDegree
    SimpleGraph.isRegularOfDegree_dodecahedronGraph hreg hconn dodMap
    (hlayer_inj.comp dodTag_injective) hdod_hom
  exact ⟨iso.symm⟩

end DodecahedronIso

end Papers.arxiv_2506_05861
