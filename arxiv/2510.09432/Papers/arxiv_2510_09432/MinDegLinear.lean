module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Vroon, Hans L. Bodlaender, "On Stable
   Cutsets in General and Minimum Degree Constrained Graphs", arXiv:2510.09432v1,
   https://arxiv.org/abs/2510.09432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import Papers.arxiv_2510_09432.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Stable Cutsets in Graphs with Minimum Degree `c · n` (`c < 1`)

This module formalizes Section 5 of Vroon and Bodlaender (`arXiv:2510.09432`,
`scsminimumdegreecn.tex:1-152`):

* **Theorem 14** (`thrm:maxMinDegSCS`, `scsminimumdegreecn.tex:11-13`) & **Corollary 15**
  (`L27-29`): no graph with `δ > (2/3)(n - 1)` contains a stable cutset, so every graph with a
  stable cutset satisfies `δ ≤ (2/3)(n - 1)`, together with the sharp extremal 7-vertex graph
  (`extremalStableCutsetGraph7`) achieving `δ = 4 = (2/3)(7 - 1)` with equality.
* **Lemma 16** (`lem:commonNeighMinDegHalfN`, `scsminimumdegreecn.tex:43-45`): in any graph with
  `δ ≥ n / 2`, every pair of non-adjacent vertices shares at least one common neighbor (at least two
  when distinct), and the graph is connected whenever nonempty.
* **Claims 17–19** (`clm:polyAlgSizesSets`, `clm:polyAlgHowManyLabeled`,
  `clm:polyAlgAllVtxsTwoPossibleLabels`, `scsminimumdegreecn.tex:56-98`): cardinality bounds on
  `X, Y, F`, at least `n / 2 + 2` singleton-annotated vertices, and `|p(w)| ≤ 2` for every vertex
  after `applyRules`.
* **Theorem 20** (`thrm:halfDegreePolyAlgo`, `scsminimumdegreecn.tex:102-104`): native multi-tape
  Turing-machine polynomial-time algorithm `solveHalfDeg` deciding `StableCutset` on all graphs
  with `δ ≥ n / 2`, and `StableCutsetHalfDeg ∈ Cslib.Complexity.P encGraph`.
* **Claims 21–22** (`clm:kernSetSizes`, `clm:kernAnnotatedWithOne`,
  `scsminimumdegreecn.tex:116-138`) & **Theorem 23** (`L142-152`): distance-2 seeding equivalence
  on connected graphs, cardinality bounds for `δ ≥ n / 2 - k`, Beigel–Eppstein `(3, 2)`-CSP
  reduction to at most `4k - 3` variables, polynomial-time Turing kernelization into `O(k^2)`-bit
  `(3, 2)`-CSP kernels, and fixed-parameter tractability (`∈ FPT` and `HasKernel`).
-/

public section

namespace Papers.arxiv_2510_09432

open PaperLib
open Cslib.Logic.PL Turing.MultiTapeTM

/-! ## Section 5.1: Extremal Upper Bound on Minimum Degree -/

/-- **Theorem 14** (`thrm:maxMinDegSCS`, `scsminimumdegreecn.tex:11-13`): a finite simple graph `G`
with minimum degree `δ > (2 / 3) * (n - 1)` does not contain a stable cutset. -/
theorem maxMinDeg_no_stableCutset {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj]
    (h : (2 / 3 : ℝ) * ((Fintype.card V : ℝ) - 1) < (G.minDegree : ℝ)) :
    ¬ PaperLib.SimpleGraph.HasStableCutset G :=
  PaperLib.SimpleGraph.not_hasStableCutset_of_two_thirds_lt_minDegree h

/-- **Corollary 15** (`scsminimumdegreecn.tex:27-29`): every finite simple graph containing a stable
cutset has minimum degree `δ ≤ (2 / 3) * (n - 1)`. -/
theorem minDegree_le_two_thirds_of_hasStableCutset {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (h : PaperLib.SimpleGraph.HasStableCutset G) :
    (G.minDegree : ℝ) ≤ (2 / 3 : ℝ) * ((Fintype.card V : ℝ) - 1) :=
  le_of_not_gt fun hgt ↦ maxMinDeg_no_stableCutset hgt h

/-- Sharp extremal 7-vertex graph (`|A| = 2, |B| = 2, |S| = 3`, `scsminimumdegreecn.tex:16, 31-36`)
achieving `δ = 4 = (2 / 3) * (7 - 1)` with exact equality while admitting a stable cutset. -/
@[expose] def extremalStableCutsetGraph7 : _root_.SimpleGraph (Fin 7) where
  Adj i j :=
    i ≠ j ∧ ((i.1 < 2 ∧ j.1 < 2) ∨ (2 ≤ i.1 ∧ i.1 < 4 ∧ 2 ≤ j.1 ∧ j.1 < 4) ∨
      (i.1 < 4 ∧ 4 ≤ j.1) ∨ (4 ≤ i.1 ∧ j.1 < 4))
  symm := ⟨fun i j h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h3, h4, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩

instance instDecidableAdjExtremal7 : DecidableRel extremalStableCutsetGraph7.Adj :=
  fun i j ↦ (inferInstance : Decidable (
    i ≠ j ∧ ((i.1 < 2 ∧ j.1 < 2) ∨ (2 ≤ i.1 ∧ i.1 < 4 ∧ 2 ≤ j.1 ∧ j.1 < 4) ∨
      (i.1 < 4 ∧ 4 ≤ j.1) ∨ (4 ≤ i.1 ∧ j.1 < 4))))

/-- Sharpness witness for Theorem 14 / Corollary 15: `extremalStableCutsetGraph7` has `7` vertices,
minimum degree `4 = (2 / 3) * (7 - 1)`, and admits a stable cutset `{4, 5, 6}`. -/
theorem extremalStableCutsetGraph7_sharp :
    PaperLib.SimpleGraph.HasStableCutset extremalStableCutsetGraph7 ∧
      (extremalStableCutsetGraph7.minDegree : ℝ) =
        (2 / 3 : ℝ) * ((Fintype.card (Fin 7) : ℝ) - 1) := by
  refine ⟨⟨{(4 : Fin 7), 5, 6}, ?_, PaperLib.SimpleGraph.isCutset_iff_exists_separation.mpr ?_⟩, ?_⟩
  · intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all [extremalStableCutsetGraph7]
  · refine ⟨{(0 : Fin 7), 1}, {(2 : Fin 7), 3}, ⟨0, by simp⟩, ⟨2, by simp⟩,
      Set.disjoint_left.mpr fun x h1 h2 ↦ by fin_cases x <;> simp_all, ?_, ?_⟩
    · ext x; fin_cases x <;> simp
    · intro u hu v hv
      fin_cases u <;> fin_cases v <;> simp_all [extremalStableCutsetGraph7]
  · have hmin : extremalStableCutsetGraph7.minDegree = 4 := by
      obtain ⟨v_min, hv_min⟩ := extremalStableCutsetGraph7.exists_minimal_degree_vertex
      rw [hv_min, ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases v_min <;> decide
    rw [hmin, Fintype.card_fin]
    norm_num

/-! ## Section 5.2: Polynomial-Time Algorithm for `δ ≥ n / 2` -/

/-- **Lemma 16** (`lem:commonNeighMinDegHalfN`, `scsminimumdegreecn.tex:43-45`): in any finite
graph `G` with `δ ≥ n / 2`, every pair `(u, v)` of non-adjacent vertices has at least one common
neighbor. -/
theorem commonNeighbor_of_half_minDegree {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    {u v : V} (hnadj : ¬ G.Adj u v) :
    (G.neighborSet u ∩ G.neighborSet v).Nonempty :=
  PaperLib.SimpleGraph.nonempty_commonNeighbors_of_not_adj hdeg hnadj

/-- Every nonempty finite graph with `δ ≥ n / 2` is connected. -/
theorem connected_of_half_minDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ)) :
    G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases hadj : G.Adj u v
  · exact hadj.reachable
  · obtain ⟨w, huw, hvw⟩ := commonNeighbor_of_half_minDegree hdeg hadj
    exact ((G.mem_neighborSet u w).mp huw).reachable.trans
      ((G.mem_neighborSet v w).mp hvw).symm.reachable

section VertexSetDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Common neighbors `N(u) ∩ N(v)` (`r = |N(u) ∩ N(v)|` in `scsminimumdegreecn.tex:54`). -/
abbrev commonNeigh (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- Exclusive neighbors of `u`: `X = N(u) \ (N(u) ∩ N(v))` (`scsminimumdegreecn.tex:54`). -/
abbrev setX (u v : V) : Finset V :=
  G.neighborFinset u \ commonNeigh G u v

/-- Exclusive neighbors of `v`: `Y = N(v) \ (N(u) ∩ N(v))` (`scsminimumdegreecn.tex:54`). -/
abbrev setY (u v : V) : Finset V :=
  G.neighborFinset v \ commonNeigh G u v

/-- Remaining vertices `F = V \ ({u, v} ∪ X ∪ Y ∪ (N(u) ∩ N(v)))`
(`scsminimumdegreecn.tex:54, 63` and Figure 7). -/
abbrev setF (u v : V) : Finset V :=
  Finset.univ \ ({u, v} ∪ setX G u v ∪ setY G u v ∪ commonNeigh G u v)

theorem card_partition_nonadj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (setX G u v).card + (commonNeigh G u v).card = G.degree u ∧
      (setY G u v).card + (commonNeigh G u v).card = G.degree v ∧
      2 + (commonNeigh G u v).card + (setX G u v).card + (setY G u v).card +
        (setF G u v).card = Fintype.card V := by
  have hsub_u : commonNeigh G u v ⊆ G.neighborFinset u := Finset.inter_subset_left
  have hsub_v : commonNeigh G u v ⊆ G.neighborFinset v := Finset.inter_subset_right
  have hXu : (setX G u v).card + (commonNeigh G u v).card = G.degree u :=
    Finset.card_sdiff_add_card_eq_card hsub_u
  have hYv : (setY G u v).card + (commonNeigh G u v).card = G.degree v :=
    Finset.card_sdiff_add_card_eq_card hsub_v
  have hd_uv_X : Disjoint ({u, v} : Finset V) (setX G u v) := by
    rw [Finset.disjoint_left]
    intro w hw huvX
    have hwu : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp huvX).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact G.ne_of_adj hwu rfl
    · exact hnadj hwu
  have hd_uvX_Y : Disjoint ({u, v} ∪ setX G u v) (setY G u v) := by
    rw [Finset.disjoint_left]
    intro w hw hwY
    have hwv : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hwY).1
    rcases Finset.mem_union.mp hw with hwuv | hwX
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hwuv
      rcases hwuv with rfl | rfl
      · exact hnadj hwv.symm
      · exact G.ne_of_adj hwv rfl
    · exact (Finset.mem_sdiff.mp hwX).2
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hwX).1, (G.mem_neighborFinset v w).mpr hwv⟩)
  have hd_C : Disjoint ({u, v} ∪ setX G u v ∪ setY G u v) (commonNeigh G u v) := by
    rw [Finset.disjoint_left]
    intro w hw hwC
    obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hwC
    simp only [Finset.mem_union] at hw
    rcases hw with (hwuv | hwX) | hwY
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hwuv
      rcases hwuv with rfl | rfl
      · exact G.notMem_neighborFinset_self w hwu
      · exact G.notMem_neighborFinset_self w hwv
    · exact (Finset.mem_sdiff.mp hwX).2 hwC
    · exact (Finset.mem_sdiff.mp hwY).2 hwC
  have hF_add := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ ({u, v} ∪ setX G u v ∪ setY G u v ∪ commonNeigh G u v))
  rw [Finset.card_univ, Finset.card_union_of_disjoint hd_C, Finset.card_union_of_disjoint hd_uvX_Y,
    Finset.card_union_of_disjoint hd_uv_X, Finset.card_pair hne] at hF_add
  dsimp only [setF]
  exact ⟨hXu, hYv, by omega⟩

/-- **Claim 17** (`clm:polyAlgSizesSets`, `scsminimumdegreecn.tex:56-58`): under `δ ≥ n / 2`, for
any non-adjacent distinct pair `(u, v)` with `r = (commonNeigh G u v).card`,
`|X| ≥ n / 2 - r`, `|Y| ≥ n / 2 - r`, and `|F| ≤ r - 2`. -/
theorem polyAlg_set_sizes (hdeg : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (Fintype.card V : ℝ) / 2 - ((commonNeigh G u v).card : ℝ) ≤ ((setX G u v).card : ℝ) ∧
      (Fintype.card V : ℝ) / 2 - ((commonNeigh G u v).card : ℝ) ≤ ((setY G u v).card : ℝ) ∧
      ((setF G u v).card : ℝ) ≤ ((commonNeigh G u v).card : ℝ) - 2 := by
  obtain ⟨hXu, hYv, htot⟩ := card_partition_nonadj G hne hnadj
  have hdu : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree u)
  have hdv : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree v)
  have hXu_r : ((setX G u v).card : ℝ) + ((commonNeigh G u v).card : ℝ) = (G.degree u : ℝ) := by
    exact_mod_cast hXu
  have hYv_r : ((setY G u v).card : ℝ) + ((commonNeigh G u v).card : ℝ) = (G.degree v : ℝ) := by
    exact_mod_cast hYv
  have htot_r : 2 + ((commonNeigh G u v).card : ℝ) + ((setX G u v).card : ℝ) +
      ((setY G u v).card : ℝ) + ((setF G u v).card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast htot
  exact ⟨by linarith, by linarith, by linarith⟩

theorem applyRules_seedAB_props {u v : V} (hne : u ≠ v) (_hnadj : ¬ G.Adj u v)
    (hne_p : ∀ w : V, applyRules G (seedAB u v) w ≠ ∅) :
    let p := applyRules G (seedAB u v)
    p u = {.A} ∧ p v = {.B} ∧
      (∀ s ∈ commonNeigh G u v, p s = {.S}) ∧
      (∀ s₁ ∈ commonNeigh G u v, ∀ s₂ ∈ commonNeigh G u v, ¬ G.Adj s₁ s₂) ∧
      (∀ x ∈ setX G u v, .B ∉ p x) ∧
      (∀ y ∈ setY G u v, .A ∉ p y) ∧
      ∀ s ∈ commonNeigh G u v, ∀ w ∈ G.neighborFinset s ∩ (setX G u v ∪ setY G u v),
        (p w).card = 1 := by
  dsimp only
  set p := applyRules G (seedAB u v)
  have hpu : p u = {.A} := by
    have hsub : p u ⊆ {.A} := (applyRules_subset G (seedAB u v) u).trans (by rw [seedAB_left hne])
    exact (Finset.subset_singleton_iff.mp hsub).resolve_left (hne_p u)
  have hpv : p v = {.B} := by
    have hsub : p v ⊆ {.B} := (applyRules_subset G (seedAB u v) v).trans (by rw [seedAB_right])
    exact (Finset.subset_singleton_iff.mp hsub).resolve_left (hne_p v)
  have hps : ∀ s ∈ commonNeigh G u v, p s = {.S} := by
    intro s hs
    obtain ⟨hus, hvs⟩ := Finset.mem_inter.mp hs
    have hnB : .B ∉ p s := (applyRules_closed G ((G.mem_neighborFinset u s).mp hus)).1 hpu
    have hnA : .A ∉ p s := (applyRules_closed G ((G.mem_neighborFinset v s).mp hvs)).2.1 hpv
    have hsub : p s ⊆ {.S} := by
      intro c hc
      cases c
      · exact (hnA hc).elim
      · exact (hnB hc).elim
      · exact Finset.mem_singleton_self SCSLabel.S
    exact (Finset.subset_singleton_iff.mp hsub).resolve_left (hne_p s)
  have hno_ss : ∀ s₁ ∈ commonNeigh G u v, ∀ s₂ ∈ commonNeigh G u v, ¬ G.Adj s₁ s₂ := by
    intro s₁ hs₁ s₂ hs₂ hadj
    have hnS : .S ∉ p s₂ := (applyRules_closed G hadj).2.2 (hps s₁ hs₁)
    rw [hps s₂ hs₂] at hnS
    exact hnS (Finset.mem_singleton_self SCSLabel.S)
  have hnB_X : ∀ x ∈ setX G u v, .B ∉ p x := fun x hx ↦
    (applyRules_closed G ((G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hx).1)).1 hpu
  have hnA_Y : ∀ y ∈ setY G u v, .A ∉ p y := fun y hy ↦
    (applyRules_closed G ((G.mem_neighborFinset v y).mp (Finset.mem_sdiff.mp hy).1)).2.1 hpv
  refine ⟨hpu, hpv, hps, hno_ss, hnB_X, hnA_Y, fun s hs w hw ↦ ?_⟩
  obtain ⟨hsw, hwXY⟩ := Finset.mem_inter.mp hw
  have hnS : .S ∉ p w := (applyRules_closed G ((G.mem_neighborFinset s w).mp hsw)).2.2 (hps s hs)
  rcases Finset.mem_union.mp hwXY with hwX | hwY
  · have hnB := hnB_X w hwX
    have hsub : p w ⊆ {.A} := fun c hc ↦ by
      cases c
      · exact Finset.mem_singleton_self SCSLabel.A
      · exact (hnB hc).elim
      · exact (hnS hc).elim
    rw [(Finset.subset_singleton_iff.mp hsub).resolve_left (hne_p w), Finset.card_singleton]
  · have hnA := hnA_Y w hwY
    have hsub : p w ⊆ {.B} := fun c hc ↦ by
      cases c
      · exact (hnA hc).elim
      · exact Finset.mem_singleton_self SCSLabel.B
      · exact (hnS hc).elim
    rw [(Finset.subset_singleton_iff.mp hsub).resolve_left (hne_p w), Finset.card_singleton]

theorem degree_commonNeigh_decomp {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hne_p : ∀ w : V, applyRules G (seedAB u v) w ≠ ∅) {s : V} (hs : s ∈ commonNeigh G u v) :
    G.degree s = 2 + (G.neighborFinset s ∩ (setX G u v ∪ setY G u v)).card +
      (G.neighborFinset s ∩ setF G u v).card := by
  obtain ⟨_, _, _, hno_ss, _, _, _⟩ := applyRules_seedAB_props G hne hnadj hne_p
  obtain ⟨hus, hvs⟩ := Finset.mem_inter.mp hs
  have hsu : G.Adj s u := ((G.mem_neighborFinset u s).mp hus).symm
  have hsv : G.Adj s v := ((G.mem_neighborFinset v s).mp hvs).symm
  have hsplit : G.neighborFinset s =
      ({u, v} ∪ (G.neighborFinset s ∩ (setX G u v ∪ setY G u v))) ∪
        (G.neighborFinset s ∩ setF G u v) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter]
    constructor
    · intro hsw
      by_cases hwuv : w = u ∨ w = v
      · exact Or.inl (Or.inl hwuv)
      · by_cases hwXY : w ∈ setX G u v ∨ w ∈ setY G u v
        · exact Or.inl (Or.inr ⟨hsw, hwXY⟩)
        · have hwnC : w ∉ commonNeigh G u v := fun hwC ↦
            hno_ss s hs w hwC ((G.mem_neighborFinset s w).mp hsw)
          refine Or.inr ⟨hsw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩⟩
          rw [not_or] at hwuv hwXY
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨⟨⟨hwuv, hwXY.1⟩, hwXY.2⟩, hwnC⟩
    · rintro (((hwu | hwv) | ⟨hsw, _⟩) | ⟨hsw, _⟩)
      · rw [hwu]; exact (G.mem_neighborFinset s u).mpr hsu
      · rw [hwv]; exact (G.mem_neighborFinset s v).mpr hsv
      · exact hsw
      · exact hsw
  have hd1 : Disjoint ({u, v} : Finset V) (G.neighborFinset s ∩ (setX G u v ∪ setY G u v)) := by
    rw [Finset.disjoint_left]
    intro w hw h2
    rcases Finset.mem_union.mp (Finset.mem_inter.mp h2).2 with hwX | hwY
    · have hwu := (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hwX).1
      rcases (by simpa using hw : w = u ∨ w = v) with rfl | rfl
      · exact G.ne_of_adj hwu rfl
      · exact hnadj hwu
    · have hwv := (G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hwY).1
      rcases (by simpa using hw : w = u ∨ w = v) with rfl | rfl
      · exact hnadj hwv.symm
      · exact G.ne_of_adj hwv rfl
  have hd2 : Disjoint ({u, v} ∪ (G.neighborFinset s ∩ (setX G u v ∪ setY G u v)))
      (G.neighborFinset s ∩ setF G u v) := by
    rw [Finset.disjoint_left]
    intro w hw hF
    have hwF := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hF).2).2
    rcases Finset.mem_union.mp hw with hwuv | hwXY
    · exact hwF (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inl hwuv))))))
    · rcases Finset.mem_union.mp (Finset.mem_inter.mp hwXY).2 with hX | hY
      · exact hwF (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inr hX))))))
      · exact hwF (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hY))))
  conv_lhs =>
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hsplit,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_pair hne]

/-- **Claim 18** (`clm:polyAlgHowManyLabeled`, `scsminimumdegreecn.tex:76-78`): under `δ ≥ n / 2`,
when `applyRules G (seedAB u v)` has no empty domain, at least `n / 2 + 2` vertices are annotated
with exactly one possible label. -/
theorem polyAlg_card_singleton_annotated (hdeg : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hne_p : ∀ w : V, applyRules G (seedAB u v) w ≠ ∅) :
    (Fintype.card V : ℝ) / 2 + 2 ≤
      ((Finset.univ.filter fun w ↦ (applyRules G (seedAB u v) w).card = 1).card : ℝ) := by
  have hnat_deg : Fintype.card V ≤ 2 * G.minDegree := by
    have : (Fintype.card V : ℝ) ≤ ((2 * G.minDegree : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp this
  have hr2 : 2 ≤ (commonNeigh G u v).card :=
    PaperLib.SimpleGraph.two_le_card_commonNeighbors_of_not_adj hnat_deg hne hnadj
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (commonNeigh G u v).card)
  obtain ⟨hpu, hpv, hps, _, _, _, hXY1⟩ := applyRules_seedAB_props G hne hnadj hne_p
  have hdeg_s := degree_commonNeigh_decomp G hne hnadj hne_p hs
  have hNF_le : (G.neighborFinset s ∩ setF G u v).card ≤ (setF G u v).card :=
    Finset.card_le_card Finset.inter_subset_right
  have ⟨_, _, hF_le⟩ := polyAlg_set_sizes G hdeg hne hnadj
  let S1 := ({u, v} ∪ commonNeigh G u v) ∪ (G.neighborFinset s ∩ (setX G u v ∪ setY G u v))
  have hS1_sub : S1 ⊆ Finset.univ.filter fun w ↦ (applyRules G (seedAB u v) w).card = 1 := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    simp only [S1, Finset.mem_union] at hw
    rcases hw with (hwuv | hwC) | hwXY
    · rcases (by simpa using hwuv : w = u ∨ w = v) with rfl | rfl
      · rw [hpu]; rfl
      · rw [hpv]; rfl
    · rw [hps w hwC]; rfl
    · exact hXY1 s hs w hwXY
  have hd_uv_C : Disjoint ({u, v} : Finset V) (commonNeigh G u v) := by
    rw [Finset.disjoint_left]
    intro w hw hwC
    rcases (by simpa using hw : w = u ∨ w = v) with rfl | rfl
    · exact G.notMem_neighborFinset_self w (Finset.mem_inter.mp hwC).1
    · exact G.notMem_neighborFinset_self w (Finset.mem_inter.mp hwC).2
  have hd_uvC_XY : Disjoint ({u, v} ∪ commonNeigh G u v)
      (G.neighborFinset s ∩ (setX G u v ∪ setY G u v)) := by
    rw [Finset.disjoint_left]
    intro w hw hwXY
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hwXY).2 with hwX | hwY
    · rcases Finset.mem_union.mp hw with hwuv | hwC
      · have hwu := (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hwX).1
        rcases (by simpa using hwuv : w = u ∨ w = v) with rfl | rfl
        · exact G.ne_of_adj hwu rfl
        · exact hnadj hwu
      · exact (Finset.mem_sdiff.mp hwX).2 hwC
    · rcases Finset.mem_union.mp hw with hwuv | hwC
      · have hwv := (G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hwY).1
        rcases (by simpa using hwuv : w = u ∨ w = v) with rfl | rfl
        · exact hnadj hwv.symm
        · exact G.ne_of_adj hwv rfl
      · exact (Finset.mem_sdiff.mp hwY).2 hwC
  have hS1_card : S1.card =
      2 + (commonNeigh G u v).card + (G.neighborFinset s ∩ (setX G u v ∪ setY G u v)).card := by
    dsimp only [S1]
    rw [Finset.card_union_of_disjoint hd_uvC_XY, Finset.card_union_of_disjoint hd_uv_C,
      Finset.card_pair hne]
  have hmin_s : (G.minDegree : ℝ) ≤ (G.degree s : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree s)
  have hS1_le : (S1.card : ℝ) ≤
      ((Finset.univ.filter fun w ↦ (applyRules G (seedAB u v) w).card = 1).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hS1_sub)
  have hdeg_s_r : (G.degree s : ℝ) =
      2 + ((G.neighborFinset s ∩ (setX G u v ∪ setY G u v)).card : ℝ) +
        ((G.neighborFinset s ∩ setF G u v).card : ℝ) := by exact_mod_cast hdeg_s
  have hNF_r : ((G.neighborFinset s ∩ setF G u v).card : ℝ) ≤ ((setF G u v).card : ℝ) :=
    Nat.cast_le.mpr hNF_le
  have hS1_r : (S1.card : ℝ) = 2 + ((commonNeigh G u v).card : ℝ) +
      ((G.neighborFinset s ∩ (setX G u v ∪ setY G u v)).card : ℝ) := by exact_mod_cast hS1_card
  linarith

omit [DecidableEq V] in
/-- Helper: any vertex adjacent to a singleton-annotated vertex in `applyRules G p` has at most
two possible labels. -/
theorem card_le_two_of_adj_singleton {p : Annotation V} {z w : V} (hadj : G.Adj z w)
    (h1 : (applyRules G p z).card = 1) :
    (applyRules G p w).card ≤ 2 := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
  cases c
  · have hnB := (applyRules_closed G hadj).1 hc
    exact (Finset.card_le_card (Finset.subset_erase.mpr
      ⟨Finset.subset_univ _, hnB⟩)).trans (by decide)
  · have hnA := (applyRules_closed G hadj).2.1 hc
    exact (Finset.card_le_card (Finset.subset_erase.mpr
      ⟨Finset.subset_univ _, hnA⟩)).trans (by decide)
  · have hnS := (applyRules_closed G hadj).2.2 hc
    exact (Finset.card_le_card (Finset.subset_erase.mpr
      ⟨Finset.subset_univ _, hnS⟩)).trans (by decide)

/-- **Claim 19** (`clm:polyAlgAllVtxsTwoPossibleLabels`, `scsminimumdegreecn.tex:88-90`): under
`δ ≥ n / 2`, when `applyRules G (seedAB u v)` has no empty domain, every vertex in `G` has at most
two possible labels. -/
theorem polyAlg_all_le_two_labels (hdeg : (Fintype.card V : ℝ) / 2 ≤ (G.minDegree : ℝ))
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hne_p : ∀ w : V, applyRules G (seedAB u v) w ≠ ∅) :
    ∀ w : V, (applyRules G (seedAB u v) w).card ≤ 2 := by
  intro w
  set p := applyRules G (seedAB u v)
  by_cases hw3 : (p w).card ≤ 2
  · exact hw3
  · exfalso
    let U1 := Finset.univ.filter fun z ↦ (p z).card = 1
    have hU1 := polyAlg_card_singleton_annotated G hdeg hne hnadj hne_p
    have hwnU1 : w ∉ U1 := fun hm ↦ by
      have := (Finset.mem_filter.mp hm).2; omega
    have hrest_card : ((Finset.univ \ U1).erase w).card + 1 + U1.card = Fintype.card V := by
      have hwm : w ∈ Finset.univ \ U1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwnU1⟩
      rw [Finset.card_erase_of_mem hwm,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨w, hwm⟩),
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U1), Finset.card_univ]
    have hrest_r : (((Finset.univ \ U1).erase w).card : ℝ) + 1 + (U1.card : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast hrest_card
    have hdw_r : (Fintype.card V : ℝ) / 2 ≤ ((G.neighborFinset w).card : ℝ) :=
      hdeg.trans (Nat.cast_le.mpr (G.minDegree_le_degree w))
    have hnot_sub : ¬ (G.neighborFinset w ⊆ (Finset.univ \ U1).erase w) := by
      intro hsub
      have hle : ((G.neighborFinset w).card : ℝ) ≤ (((Finset.univ \ U1).erase w).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith
    have hex_z : ∃ z ∈ G.neighborFinset w, z ∈ U1 := by
      by_contra hno; push Not at hno
      exact hnot_sub fun z hz ↦ Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset w z).mp hz)).symm,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hno z hz⟩⟩
    obtain ⟨z, hzw, hzU1⟩ := hex_z
    have hle2 := card_le_two_of_adj_singleton G
      ((G.mem_neighborFinset w z).mp hzw).symm (Finset.mem_filter.mp hzU1).2
    exact hw3 hle2

end VertexSetDecomposition

/-! ### Multi-Tape Turing-Machine Polynomial-Time Algorithm for `δ ≥ n / 2` (Theorem 20) -/

/-- Encoding of an annotation list `List (ℕ × ℕ)` (`(vertex, labelTag)` with `labelTag ∈ {0, 1, 2}`)
used by the native polynomial-time `applyRules` + `TwoSAT` solver. -/
abbrev encAnnList : List (ℕ × ℕ) ↪ List Bool :=
  encList (encPair encNat encUnary)

/-- Full annotation list `[(w, 0), (w, 1), (w, 2)]` over `w ∈ G.distinctVertices`. -/
def allAnnPairs (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  G.distinctVertices.flatMap fun w ↦ [(w, 0), (w, 1), (w, 2)]

/-- Seeded annotation list for `p(u) = {A}` (`0`) and `p(v) = {B}` (`1`). -/
def seedABList (G : Cslib.Complexity.Graph) (u v : ℕ) : List (ℕ × ℕ) :=
  (allAnnPairs G).filter fun wc ↦
    if wc.1 = v then decide (wc.2 = 1)
    else if wc.1 = u then decide (wc.2 = 0)
    else true

/-- Executable check whether vertex `u` has singleton label `{c}` in annotation list `s`. -/
def hasOnlyLabel (s : List (ℕ × ℕ)) (u c : ℕ) : Bool :=
  (s.any fun p ↦ decide (p.1 = u) && decide (p.2 = c)) &&
    !(s.any fun p ↦ decide (p.1 = u) && decide (p.2 ≠ c))

/-- One simultaneous propagation pass of Lemma 1 on annotation list `s`. -/
def stepPruneList (G : Cslib.Complexity.Graph) (s : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (allAnnPairs G).filter fun wc ↦
    (s.any fun p ↦ decide (p.1 = wc.1) && decide (p.2 = wc.2)) &&
      !(G.distinctVertices.any fun u ↦
        G.adjBool u wc.1 &&
          ((decide (wc.2 = 1) && hasOnlyLabel s u 0) ||
           (decide (wc.2 = 0) && hasOnlyLabel s u 1) ||
           (decide (wc.2 = 2) && hasOnlyLabel s u 2)))

/-- Fixed-point saturation (`3 * n + 1` passes) of `stepPruneList` on `G`. -/
def saturateList (G : Cslib.Complexity.Graph) (s : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (stepPruneList G)^[3 * G.distinctVertices.length + 1] s

theorem saturateList_sublist (G : Cslib.Complexity.Graph) (s : List (ℕ × ℕ)) (i : ℕ) :
    List.Sublist ((stepPruneList G)^[i] ((allAnnPairs G).filter fun wc ↦
      s.any fun p ↦ decide (p.1 = wc.1) && decide (p.2 = wc.2))) (allAnnPairs G) := by
  cases i <;>
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply', stepPruneList] <;>
    exact List.filter_sublist

/-- Compile an annotation list `s` (where every vertex has at most 2 allowed labels) into a 2-CNF
formula over variables `colVar c idx` (`c ∈ {0, 1, 2}`):
* unit clause `¬x_{w, c}` for each disallowed label `c ∉ p(w)`;
* positive clause `⋁_{c ∈ p(w)} x_{w, c}` (length `|p(w)| ≤ 2`, empty `[]` if `p(w) = ∅`);
* pairwise at-most-one 2-clauses `¬x_{w, 0} ∨ ¬x_{w, 1}`, `¬x_{w, 0} ∨ ¬x_{w, 2}`,
  `¬x_{w, 1} ∨ ¬x_{w, 2}`;
* edge-compatibility 2-clauses `¬x_{u, 0} ∨ ¬x_{v, 1}`, `¬x_{u, 1} ∨ ¬x_{v, 0}`,
  `¬x_{u, 2} ∨ ¬x_{v, 2}`. -/
def annListToTwoCNF (G : Cslib.Complexity.Graph) (s : List (ℕ × ℕ)) : CNF ℕ :=
  let V := G.distinctVertices.zipIdx
  (V.flatMap fun wi ↦
    let pos : Clause ℕ :=
      ([0, 1, 2] : List ℕ).filterMap fun c ↦
        if s.any (fun p ↦ decide (p.1 = wi.1) && decide (p.2 = c)) then
          some (colVar c wi.2, true)
        else none
    let units : CNF ℕ :=
      ([0, 1, 2] : List ℕ).flatMap fun c ↦
        if s.any (fun p ↦ decide (p.1 = wi.1) && decide (p.2 = c)) then []
        else [[(colVar c wi.2, false)]]
    [pos,
     [(colVar 0 wi.2, false), (colVar 1 wi.2, false)],
     [(colVar 0 wi.2, false), (colVar 2 wi.2, false)],
     [(colVar 1 wi.2, false), (colVar 2 wi.2, false)]] ++ units) ++
  (V.flatMap fun ui ↦ V.flatMap fun wj ↦
    if G.adjBool ui.1 wj.1 then
      [[(colVar 0 ui.2, false), (colVar 1 wj.2, false)],
       [(colVar 1 ui.2, false), (colVar 0 wj.2, false)],
       [(colVar 2 ui.2, false), (colVar 2 wj.2, false)]]
    else [])

/-- Executable test that `G.numVertices ≤ 2 * G.minDeg` (`δ ≥ n / 2`). -/
def hasHalfMinDegBool (G : Cslib.Complexity.Graph) : Bool :=
  let V := G.distinctVertices
  V.all fun u ↦ decide (V.length ≤ 2 * (V.countP fun w ↦ G.adjBool u w))

/-- Native polynomial-time Section 5.2 algorithm for `StableCutset` on graphs with `δ ≥ n / 2`
(`scsminimumdegreecn.tex:41-108`): enumerate non-adjacent distinct pairs `(u, v)`, saturate
`applyRules` on `seedAB u v`, and solve the resulting `≤ 2`-label instance via `TwoSAT.solve`. -/
def solveHalfDeg (G : Cslib.Complexity.Graph) : Bool :=
  let V := G.distinctVertices
  V.any fun u ↦ V.any fun v ↦
    decide (u ≠ v) && !(G.adjBool u v) &&
      let s := saturateList G (seedABList G u v)
      (V.all fun w ↦ s.any fun p ↦ decide (p.1 = w)) &&
        Cslib.Complexity.TwoSAT.solve (annListToTwoCNF G s)

/-- Language of binary-encoded graphs with `δ ≥ n / 2` that contain a stable cutset. -/
def StableCutsetHalfDeg : Set Cslib.Complexity.Graph :=
  {G | Graph.numVertices G ≤ 2 * Graph.minDeg G ∧ G ∈ StableCutset}

private theorem computableInPolyTime_allAnnPairs :
    ComputableInPolyTime allAnnPairs Cslib.Complexity.encGraph encAnnList := by
  have hbody : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦ ([(p.2, 0), (p.2, 1), (p.2, 2)] : List (ℕ × ℕ)))
      (encPair Cslib.Complexity.encGraph encNat) encAnnList := by
    fun_prop
  unfold allAnnPairs
  exact ComputableInPolyTime.flatMapWithInput
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices hbody

private theorem computableInPolyTime_stepPruneList :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦ stepPruneList p.1 p.2)
      (encPair Cslib.Complexity.encGraph encAnnList) encAnnList := by
  have hall : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦ allAnnPairs p.1)
      (encPair Cslib.Complexity.encGraph encAnnList) encAnnList :=
    computableInPolyTime_allAnnPairs.comp (ComputableInPolyTime.fst _ _)
  have honly : ∀ c : ℕ, ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ ↦
        hasOnlyLabel q.1.1.2 q.2 c)
      (encPair (encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))
        encNat) encBool := by
    intro c
    unfold hasOnlyLabel
    fun_prop
  have := honly 0; have := honly 1; have := honly 2
  have hpred : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        (p.1.2.any fun q ↦ decide (q.1 = p.2.1) && decide (q.2 = p.2.2)) &&
          !(p.1.1.distinctVertices.any fun u ↦
            p.1.1.adjBool u p.2.1 &&
              ((decide (p.2.2 = 1) && hasOnlyLabel p.1.2 u 0) ||
               (decide (p.2.2 = 0) && hasOnlyLabel p.1.2 u 1) ||
               (decide (p.2.2 = 2) && hasOnlyLabel p.1.2 u 2))))
      (encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))
      encBool := by
    have hG2 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ p.1.1)
        (encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))
        Cslib.Complexity.encGraph := by fun_prop
    have hV : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ p.1.1.distinctVertices)
        (encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))
        (encList encNat) :=
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG2
    fun_prop
  unfold stepPruneList
  exact ComputableInPolyTime.filterWithInput hall hpred

theorem computableInPolyTime_saturateSeed :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
        saturateList p.1.1 (seedABList p.1.1 p.1.2 p.2))
      (encPair (encPair Cslib.Complexity.encGraph encNat) encNat) encAnnList := by
  let encIn := encPair (encPair Cslib.Complexity.encGraph encNat) encNat
  have hG : ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ x.1.1) encIn Cslib.Complexity.encGraph := by
    dsimp only [encIn]; fun_prop
  have hn : ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ 3 * x.1.1.distinctVertices.length + 1)
      encIn encUnary := by
    have hlen : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ x.1.1.distinctVertices.length)
        encIn encUnary :=
      (ComputableInPolyTime.length_list encNat).comp
        (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG)
    fun_prop
  have hseed : ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ seedABList x.1.1 x.1.2 x.2)
      encIn encAnnList := by
    have hall := computableInPolyTime_allAnnPairs.comp hG
    unfold seedABList
    exact ComputableInPolyTime.filterWithInput hall (by dsimp only [encIn]; fun_prop)
  exact ComputableInPolyTime.iterateWith hG hn hseed computableInPolyTime_stepPruneList
    (computableInPolyTime_allAnnPairs.comp hG).polyBounded_length fun x i _ ↦ by
      apply length_encList_sublist (encPair encNat encUnary)
      cases i <;>
        simp only [Function.iterate_zero_apply, Function.iterate_succ_apply', seedABList,
          stepPruneList] <;>
        exact List.filter_sublist

theorem computableInPolyTime_annListToTwoCNF :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦ annListToTwoCNF p.1 p.2)
      (encPair Cslib.Complexity.encGraph encAnnList) Cslib.Complexity.encCNF := by
  have h0 := @computableInPolyTime_colVar 0
  have h1 := @computableInPolyTime_colVar 1
  have h2 := @computableInPolyTime_colVar 2
  have hV : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦ p.1.distinctVertices.zipIdx)
      (encPair Cslib.Complexity.encGraph encAnnList)
      (encList (encPair encNat encUnary)) := by
    have hzip : ComputableInPolyTime (List.zipIdx (α := ℕ))
        (encList encNat) (encList (encPair encNat encUnary)) := by fun_prop
    exact hzip.comp (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (ComputableInPolyTime.fst _ _))
  -- Rewrite filterMap/flatMap over [0, 1, 2] explicitly as list appends for `fun_prop`:
  have heq : (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦ annListToTwoCNF p.1 p.2) =
      fun p ↦
        let V := p.1.distinctVertices.zipIdx
        (V.flatMap fun wi ↦
          let b0 := p.2.any fun q ↦ decide (q.1 = wi.1) && decide (q.2 = 0)
          let b1 := p.2.any fun q ↦ decide (q.1 = wi.1) && decide (q.2 = 1)
          let b2 := p.2.any fun q ↦ decide (q.1 = wi.1) && decide (q.2 = 2)
          let pos : Clause ℕ :=
            (if b0 then [(colVar 0 wi.2, true)] else []) ++
            (if b1 then [(colVar 1 wi.2, true)] else []) ++
            (if b2 then [(colVar 2 wi.2, true)] else [])
          let units : CNF ℕ :=
            (if b0 then [] else [[(colVar 0 wi.2, false)]]) ++
            (if b1 then [] else [[(colVar 1 wi.2, false)]]) ++
            (if b2 then [] else [[(colVar 2 wi.2, false)]])
          [pos,
           [(colVar 0 wi.2, false), (colVar 1 wi.2, false)],
           [(colVar 0 wi.2, false), (colVar 2 wi.2, false)],
           [(colVar 1 wi.2, false), (colVar 2 wi.2, false)]] ++ units) ++
        (V.flatMap fun ui ↦ V.flatMap fun wj ↦
          if p.1.adjBool ui.1 wj.1 then
            [[(colVar 0 ui.2, false), (colVar 1 wj.2, false)],
             [(colVar 1 ui.2, false), (colVar 0 wj.2, false)],
             [(colVar 2 ui.2, false), (colVar 2 wj.2, false)]]
          else []) := by
    funext ⟨G, s⟩
    simp only [annListToTwoCNF]
    congr 2
    funext wi
    cases h0' : s.any (fun q ↦ decide (q.1 = wi.1) && decide (q.2 = 0)) <;>
      cases h1' : s.any (fun q ↦ decide (q.1 = wi.1) && decide (q.2 = 1)) <;>
      cases h2' : s.any (fun q ↦ decide (q.1 = wi.1) && decide (q.2 = 2)) <;>
      simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil,
        h0', h1', h2', Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append,
        List.cons_append]
  rw [heq]
  have hvtx : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        let b0 := q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = 0)
        let b1 := q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = 1)
        let b2 := q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = 2)
        let pos : Clause ℕ :=
          (if b0 then [(colVar 0 q.2.2, true)] else []) ++
          (if b1 then [(colVar 1 q.2.2, true)] else []) ++
          (if b2 then [(colVar 2 q.2.2, true)] else [])
        let units : CNF ℕ :=
          (if b0 then [] else [[(colVar 0 q.2.2, false)]]) ++
          (if b1 then [] else [[(colVar 1 q.2.2, false)]]) ++
          (if b2 then [] else [[(colVar 2 q.2.2, false)]])
        ([pos,
          [(colVar 0 q.2.2, false), (colVar 1 q.2.2, false)],
          [(colVar 0 q.2.2, false), (colVar 2 q.2.2, false)],
          [(colVar 1 q.2.2, false), (colVar 2 q.2.2, false)]] ++ units : CNF ℕ))
      (encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))
      Cslib.Complexity.encCNF := by
    let encQ := encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary)
    have hidx : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.2.2) encQ encUnary := by
      dsimp only [encQ]; fun_prop
    have hs_q : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.1.2) encQ encAnnList := by
      dsimp only [encQ]; fun_prop
    have hb : ∀ c : ℕ, ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = c)) encQ encBool :=
      fun _ ↦ ComputableInPolyTime.anyWithInput hs_q (by dsimp only [encQ]; fun_prop)
    have hc : ∀ c : ℕ, ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ colVar c q.2.2) encQ encNat :=
      fun _ ↦ @computableInPolyTime_colVar _ _ _ _ hidx
    have hpos_i : ∀ c : ℕ, ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          if (q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = c)) then
            [(colVar c q.2.2, true)]
          else ([] : Clause ℕ)) encQ (encList (encPair encNat encBool)) :=
      fun c ↦ (hb c).ite (have := hc c; by fun_prop) (.const [])
    have hpos : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          (if (q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = 0)) then
            [(colVar 0 q.2.2, true)] else []) ++
          (if (q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = 1)) then
            [(colVar 1 q.2.2, true)] else []) ++
          (if (q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = 2)) then
            [(colVar 2 q.2.2, true)] else [])) encQ (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (hpos_i 0) (hpos_i 1)) (hpos_i 2)
    unfold Cslib.Complexity.encCNF
    have hunit_i : ∀ c : ℕ, ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          if (q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = c)) then ([] : CNF ℕ)
          else [[(colVar c q.2.2, false)]]) encQ (encList (encList (encPair encNat encBool))) :=
      fun c ↦ (hb c).ite (.const []) (have := hc c; by fun_prop)
    have hunits := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' (hunit_i 0) (hunit_i 1)) (hunit_i 2)
    have hhead : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          [([(if (q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = 0)) then
              [(colVar 0 q.2.2, true)] else []) ++
            (if (q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = 1)) then
              [(colVar 1 q.2.2, true)] else []) ++
            (if (q.1.2.any fun r ↦ decide (r.1 = q.2.1) && decide (r.2 = 2)) then
              [(colVar 2 q.2.2, true)] else [])] : CNF ℕ).headD [],
           [(colVar 0 q.2.2, false), (colVar 1 q.2.2, false)],
           [(colVar 0 q.2.2, false), (colVar 2 q.2.2, false)],
           [(colVar 1 q.2.2, false), (colVar 2 q.2.2, false)]])
        encQ (encList (encList (encPair encNat encBool))) := by
      have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
      dsimp only [List.headD]; fun_prop
    exact ComputableInPolyTime.listAppend' hhead hunits
  have hpair : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        (if q.1.1.1.adjBool q.1.2.1 q.2.1 then
          [[(colVar 0 q.1.2.2, false), (colVar 1 q.2.2, false)],
           [(colVar 1 q.1.2.2, false), (colVar 0 q.2.2, false)],
           [(colVar 2 q.1.2.2, false), (colVar 2 q.2.2, false)]]
        else [] : CNF ℕ))
      (encPair (encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))
        (encPair encNat encUnary))
      Cslib.Complexity.encCNF := by
    have hu_idx : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.1.2.2)
        (encPair (encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))
          (encPair encNat encUnary))
        encUnary := by fun_prop
    have hw_idx : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.2.2)
        (encPair (encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))
          (encPair encNat encUnary))
        encUnary := by fun_prop
    have h0u := h0 hu_idx; have h1u := h1 hu_idx; have h2u := h2 hu_idx
    have h0w := h0 hw_idx; have h1w := h1 hw_idx; have h2w := h2 hw_idx
    unfold Cslib.Complexity.encCNF at *
    fun_prop
  have inner : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        q.1.1.distinctVertices.zipIdx.flatMap fun wj ↦
          if q.1.1.adjBool q.2.1 wj.1 then
            [[(colVar 0 q.2.2, false), (colVar 1 wj.2, false)],
             [(colVar 1 q.2.2, false), (colVar 0 wj.2, false)],
             [(colVar 2 q.2.2, false), (colVar 2 wj.2, false)]]
          else [])
      (encPair (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))
      Cslib.Complexity.encCNF :=
    ComputableInPolyTime.flatMapWithInput
      (hV.comp (ComputableInPolyTime.fst
        (encPair Cslib.Complexity.encGraph encAnnList) (encPair encNat encUnary))) hpair
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.flatMapWithInput hV hvtx)
    (ComputableInPolyTime.flatMapWithInput hV inner)

/-- Native multi-tape Turing-machine polynomial-time certificate for `solveHalfDeg`. -/
@[fun_prop]
theorem computableInPolyTime_solveHalfDeg :
    ComputableInPolyTime solveHalfDeg Cslib.Complexity.encGraph encBool := by
  have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hsat := computableInPolyTime_saturateSeed
  have hcnf := computableInPolyTime_annListToTwoCNF
  have hsolve := Cslib.Complexity.TwoSAT.computableInPolyTime_solve
  have hbody : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
        decide (p.1.2 ≠ p.2) && !(p.1.1.adjBool p.1.2 p.2) &&
          let s := saturateList p.1.1 (seedABList p.1.1 p.1.2 p.2)
          (p.1.1.distinctVertices.all fun w ↦ s.any fun q ↦ decide (q.1 = w)) &&
            Cslib.Complexity.TwoSAT.solve (annListToTwoCNF p.1.1 s))
      (encPair (encPair Cslib.Complexity.encGraph encNat) encNat) encBool := by
    have hG : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair Cslib.Complexity.encGraph encNat) encNat)
        Cslib.Complexity.encGraph := by fun_prop
    have hnonempty : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          p.1.1.distinctVertices.all fun w ↦
            (saturateList p.1.1 (seedABList p.1.1 p.1.2 p.2)).any fun q ↦ decide (q.1 = w))
        (encPair (encPair Cslib.Complexity.encGraph encNat) encNat) encBool := by
      refine ComputableInPolyTime.allWithInput (hV.comp hG) ?_
      refine ComputableInPolyTime.anyWithInput
        (hsat.comp (ComputableInPolyTime.fst
          (encPair (encPair Cslib.Complexity.encGraph encNat) encNat) encNat)) ?_
      fun_prop
    have htwo := hsolve.comp' (hcnf.comp' (hG.prod hsat))
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.bool_and' hnonempty htwo)
  unfold solveHalfDeg
  exact ComputableInPolyTime.anyWithInput hV
    (ComputableInPolyTime.anyWithInput
      (hV.comp (ComputableInPolyTime.fst Cslib.Complexity.encGraph encNat)) hbody)

@[fun_prop]
theorem computableInPolyTime_hasHalfMinDegBool :
    ComputableInPolyTime hasHalfMinDegBool Cslib.Complexity.encGraph encBool := by
  have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hlen : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦ p.1.distinctVertices.length)
      (encPair Cslib.Complexity.encGraph encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (hV.comp (ComputableInPolyTime.fst _ _))
  have hdeg : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        p.1.distinctVertices.countP fun w ↦ p.1.adjBool p.2 w)
      (encPair Cslib.Complexity.encGraph encNat) encUnary :=
    ComputableInPolyTime.countPWithInput (hV.comp (ComputableInPolyTime.fst _ _)) (by fun_prop)
  unfold hasHalfMinDegBool
  exact ComputableInPolyTime.allWithInput hV (by fun_prop)

/-- Numeric tag `0, 1, 2` of an `SCSLabel` (`A, B, S`) for list-encoded pruning states. -/
def labelToNat : SCSLabel → ℕ
  | .A => 0
  | .B => 1
  | .S => 2

@[simp] theorem labelToNat_A : labelToNat .A = 0 := by unfold labelToNat; rfl
@[simp] theorem labelToNat_B : labelToNat .B = 1 := by unfold labelToNat; rfl
@[simp] theorem labelToNat_S : labelToNat .S = 2 := by unfold labelToNat; rfl

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem mem_saturateList_iff (G : Cslib.Complexity.Graph)
    {u v : {w // w ∈ G.vertices}} (wc : ℕ × ℕ) :
    wc ∈ saturateList G (seedABList G u.1 v.1) ↔
      ∃ (hw : wc.1 ∈ G.vertices) (c : SCSLabel),
        wc.2 = labelToNat c ∧ c ∈ applyRules G.induced (seedAB u v) ⟨wc.1, hw⟩ := by
  have hstep_corr : ∀ (p : Annotation {w // w ∈ G.vertices}) (s : List (ℕ × ℕ)),
      (∀ pair : ℕ × ℕ, pair ∈ s ↔ ∃ (hw : pair.1 ∈ G.vertices) (c : SCSLabel),
        pair.2 = labelToNat c ∧ c ∈ p ⟨pair.1, hw⟩) →
      ∀ pair : ℕ × ℕ, pair ∈ stepPruneList G s ↔
        ∃ (hw : pair.1 ∈ G.vertices) (c : SCSLabel),
          pair.2 = labelToNat c ∧ c ∈ applyRulesStep G.induced p ⟨pair.1, hw⟩ := by
    intro p s hs pair
    have honly_iff : ∀ (x : {w // w ∈ G.vertices}) (c : SCSLabel),
        hasOnlyLabel s x.1 (labelToNat c) = true ↔ p x = {c} := by
      intro x c
      simp only [hasOnlyLabel, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        List.any_eq_false, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨q, hq, hq1, hq2⟩, hno⟩
        obtain ⟨hx', c', hc', hmem⟩ := (hs q).mp hq
        have hcc' : c' = c := by cases c <;> cases c' <;> simp_all
        subst hcc'
        have hx_eq : (⟨q.1, hx'⟩ : {w // w ∈ G.vertices}) = x := Subtype.ext hq1
        rw [hx_eq] at hmem
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun d hd ↦ ?_⟩
        by_contra hdc
        have hne_tag : labelToNat d ≠ labelToNat c' := by
          cases d <;> cases c' <;> first | exact (hdc rfl).elim | decide
        exact hno (x.1, labelToNat d) ((hs _).mpr ⟨x.2, d, rfl, hd⟩) ⟨rfl, hne_tag⟩
      · intro hp_eq
        refine ⟨⟨(x.1, labelToNat c), (hs _).mpr ⟨x.2, c, rfl, hp_eq ▸ by simp⟩, rfl, rfl⟩,
          fun q hq ⟨hq1, hq2⟩ ↦ ?_⟩
        obtain ⟨hx', d, hd, hmem⟩ := (hs q).mp hq
        have hx_eq : (⟨q.1, hx'⟩ : {w // w ∈ G.vertices}) = x := Subtype.ext hq1
        rw [hx_eq, hp_eq, Finset.mem_singleton] at hmem
        exact hq2 (hd.trans (congrArg labelToNat hmem))
    rcases pair with ⟨w, t⟩
    simp only [stepPruneList, allAnnPairs, List.mem_filter, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.any_eq_false, not_and, decide_eq_true_eq, G.mem_distinctVertices]
    constructor
    · rintro ⟨_, ⟨⟨qw, qt⟩, hq, hq1, hq2⟩, hnot⟩
      dsimp only at hq1 hq2
      subst hq1 hq2
      obtain ⟨hwV, c, hc, hcp⟩ := (hs (qw, qt)).mp hq
      refine ⟨hwV, c, hc, (mem_applyRulesStep_iff G.induced p ⟨qw, hwV⟩ c).mpr ⟨hcp, ?_⟩⟩
      intro u huN hpu
      have hadjB : G.adjBool u.1 qw = true :=
        (G.adjBool_eq_true_iff _ _).mpr ((G.induced.mem_neighborFinset _ _).mp huN).symm
      have hnu := hnot u.1 u.2 hadjB
      dsimp only at hc
      cases c
      · have honly : hasOnlyLabel s u.1 1 = true := (honly_iff u .B).mpr hpu
        rw [labelToNat_A] at hc; simp [hc, honly] at hnu
      · have honly : hasOnlyLabel s u.1 0 = true := (honly_iff u .A).mpr hpu
        rw [labelToNat_B] at hc; simp [hc, honly] at hnu
      · have honly : hasOnlyLabel s u.1 2 = true := (honly_iff u .S).mpr hpu
        rw [labelToNat_S] at hc; simp [hc, honly] at hnu
    · rintro ⟨hwV, c, rfl, hmem⟩
      obtain ⟨hcp, hno_sing⟩ := (mem_applyRulesStep_iff G.induced p ⟨w, hwV⟩ c).mp hmem
      refine ⟨⟨w, hwV, by cases c <;> simp⟩,
        ⟨(w, labelToNat c), (hs _).mpr ⟨hwV, c, rfl, hcp⟩, rfl, rfl⟩,
        fun u huV hadjB hor ↦ ?_⟩
      have hadj : (⟨u, huV⟩ : {x // x ∈ G.vertices}) ∈ G.induced.neighborFinset ⟨w, hwV⟩ :=
        (G.induced.mem_neighborFinset _ _).mpr ((G.adjBool_eq_true_iff u w).mp hadjB).symm
      cases c
      · exact hno_sing ⟨u, huV⟩ hadj ((honly_iff ⟨u, huV⟩ .B).mp (by simpa using hor))
      · exact hno_sing ⟨u, huV⟩ hadj ((honly_iff ⟨u, huV⟩ .A).mp (by simpa using hor))
      · exact hno_sing ⟨u, huV⟩ hadj ((honly_iff ⟨u, huV⟩ .S).mp (by simpa using hor))
  have hseed_corr : ∀ pair : ℕ × ℕ, pair ∈ seedABList G u.1 v.1 ↔
      ∃ (hw : pair.1 ∈ G.vertices) (c : SCSLabel),
        pair.2 = labelToNat c ∧ c ∈ seedAB u v ⟨pair.1, hw⟩ := by
    intro ⟨w, t⟩
    simp only [seedABList, allAnnPairs, List.mem_filter, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, G.mem_distinctVertices]
    constructor
    · rintro ⟨⟨w', hw'V, hwt⟩, hcond⟩
      have h1_or_2 : ∀ (c : SCSLabel), t = labelToNat c →
          (if w = v.1 then decide (t = 1) else if w = u.1 then decide (t = 0) else true) = true →
          w = w' →
          ∃ (hw : w ∈ G.vertices) (c' : SCSLabel), t = labelToNat c' ∧ c' ∈ seedAB u v ⟨w, hw⟩ := by
        intro c htc hcnd hww'
        subst hww'
        by_cases hwv : w = v.1
        · rw [ite_eq_left hwv, decide_eq_true_eq] at hcnd
          have heq : (⟨w, hw'V⟩ : {x // x ∈ G.vertices}) = v := Subtype.ext hwv
          exact ⟨hw'V, .B, hcnd, by simp [heq]⟩
        · by_cases hwu : w = u.1
          · rw [ite_eq_right hwv, ite_eq_left hwu, decide_eq_true_eq] at hcnd
            have heq : (⟨w, hw'V⟩ : {x // x ∈ G.vertices}) = u := Subtype.ext hwu
            have hne_uv : u ≠ v := fun h ↦ hwv (hwu.trans (congrArg Subtype.val h))
            exact ⟨hw'V, .A, hcnd, by rw [heq, seedAB_left hne_uv]; simp⟩
          · have h1 : (⟨w, hw'V⟩ : {x // x ∈ G.vertices}) ≠ v :=
              fun h ↦ hwv (congrArg Subtype.val h)
            have h2 : (⟨w, hw'V⟩ : {x // x ∈ G.vertices}) ≠ u :=
              fun h ↦ hwu (congrArg Subtype.val h)
            exact ⟨hw'V, c, htc, by rw [seedAB_of_ne h2 h1]; exact mem_fullAnnotation _ _⟩
      rcases hwt with hwt | hwt | hwt
      · exact h1_or_2 .A (Prod.mk.inj hwt).2 hcond (Prod.mk.inj hwt).1
      · exact h1_or_2 .B (Prod.mk.inj hwt).2 hcond (Prod.mk.inj hwt).1
      · exact h1_or_2 .S (Prod.mk.inj hwt).2 hcond (Prod.mk.inj hwt).1
    · rintro ⟨hwV, c, rfl, hmem⟩
      refine ⟨⟨w, hwV, by cases c <;> simp⟩, ?_⟩
      by_cases hwv : w = v.1
      · have heq : (⟨w, hwV⟩ : {x // x ∈ G.vertices}) = v := Subtype.ext hwv
        rw [heq, seedAB_right, Finset.mem_singleton] at hmem
        subst hmem; rw [ite_eq_left hwv]; rfl
      · by_cases hwu : w = u.1
        · have heq : (⟨w, hwV⟩ : {x // x ∈ G.vertices}) = u := Subtype.ext hwu
          have hne_uv : u ≠ v := fun h ↦ hwv (hwu.trans (congrArg Subtype.val h))
          rw [heq, seedAB_left hne_uv, Finset.mem_singleton] at hmem
          subst hmem; rw [ite_eq_right hwv, ite_eq_left hwu]; rfl
        · rw [ite_eq_right hwv, ite_eq_right hwu]
  have hiter : ∀ n : ℕ, ∀ pair : ℕ × ℕ,
      pair ∈ (stepPruneList G)^[n] (seedABList G u.1 v.1) ↔
        ∃ (hw : pair.1 ∈ G.vertices) (c : SCSLabel),
          pair.2 = labelToNat c ∧
            c ∈ ((applyRulesStep G.induced)^[n] (seedAB u v)) ⟨pair.1, hw⟩ := by
    intro n
    induction n with
    | zero => exact hseed_corr
    | succ n ih =>
      intro pair
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep_corr _ _ ih pair
  have hlen_eq : G.distinctVertices.length = Fintype.card {w // w ∈ G.vertices} :=
    (card_induced_eq_numVertices G).symm
  rw [saturateList]
  refine (hiter (3 * G.distinctVertices.length + 1) wc).trans ?_
  refine exists_congr fun hw ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [hlen_eq]
  exact mem_iterate_applyRulesStep_iff G.induced (seedAB u v) ⟨wc.1, hw⟩ c

theorem solve_annListToTwoCNF_iff (G : Cslib.Complexity.Graph)
    (p : Annotation {w // w ∈ G.vertices}) (s : List (ℕ × ℕ))
    (hs : ∀ pair : ℕ × ℕ, pair ∈ s ↔ ∃ (hw : pair.1 ∈ G.vertices) (c : SCSLabel),
      pair.2 = labelToNat c ∧ c ∈ p ⟨pair.1, hw⟩) :
    Cslib.Complexity.TwoSAT.solve (annListToTwoCNF G s) = true ↔
      (∀ w : {x // x ∈ G.vertices}, (p w).card ≤ 2) ∧
        (annotationTo32CSP G.induced p).Satisfiable := by
  rw [Cslib.Complexity.TwoSAT.solve_eq_true_iff]
  have hany_iff : ∀ (w : {x // x ∈ G.vertices}) (c : SCSLabel),
      (s.any fun q ↦ decide (q.1 = w.1) && decide (q.2 = labelToNat c)) = true ↔ c ∈ p w := by
    intro w c
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, hq1, hq2⟩
      obtain ⟨hw', c', hc', hmem⟩ := (hs q).mp hq
      have hcc' : c' = c := by cases c <;> cases c' <;> simp_all [labelToNat]
      subst hcc'
      have heq : (⟨q.1, hw'⟩ : {x // x ∈ G.vertices}) = w := Subtype.ext hq1
      rwa [heq] at hmem
    · intro hmem
      exact ⟨(w.1, labelToNat c), (hs _).mpr ⟨w.2, c, rfl, hmem⟩, rfl, rfl⟩
  have hpos_len : ∀ (w : {x // x ∈ G.vertices}) (i : ℕ),
      (([0, 1, 2] : List ℕ).filterMap fun c ↦
        if s.any (fun q ↦ decide (q.1 = w.1) && decide (q.2 = c)) then
          some (colVar c i, true)
        else none).length = (p w).card := by
    intro w i
    have e0 : (s.any fun q ↦ decide (q.1 = w.1) && decide (q.2 = 0)) =
      decide (SCSLabel.A ∈ p w) :=
      Bool.eq_iff_iff.mpr ((hany_iff w .A).trans decide_eq_true_iff.symm)
    have e1 : (s.any fun q ↦ decide (q.1 = w.1) && decide (q.2 = 1)) =
      decide (SCSLabel.B ∈ p w) :=
      Bool.eq_iff_iff.mpr ((hany_iff w .B).trans decide_eq_true_iff.symm)
    have e2 : (s.any fun q ↦ decide (q.1 = w.1) && decide (q.2 = 2)) =
      decide (SCSLabel.S ∈ p w) :=
      Bool.eq_iff_iff.mpr ((hany_iff w .S).trans decide_eq_true_iff.symm)
    have huniv : p w = ({.A, .B, .S} : Finset SCSLabel).filter (· ∈ p w) := by
      ext c; cases c <;> simp
    rw [huniv]
    simp only [List.filterMap_cons, List.filterMap_nil, e0, e1, e2]
    by_cases mA : SCSLabel.A ∈ p w <;> by_cases mB : SCSLabel.B ∈ p w <;>
      by_cases mS : SCSLabel.S ∈ p w <;>
      simp [mA, mB, mS, Finset.filter_insert, Finset.filter_singleton]
  have hwidth_iff : (∀ cl ∈ annListToTwoCNF G s, cl.length ≤ 2) ↔
      ∀ w : {x // x ∈ G.vertices}, (p w).card ≤ 2 := by
    constructor
    · intro hw w
      let i := (G.vertexEquiv.symm w).1
      have hi : i < G.distinctVertices.length := (G.vertexEquiv.symm w).2
      have hwi : G.distinctVertices[i] = w.1 := by
        have h := G.vertexEquiv_apply (G.vertexEquiv.symm w)
        rw [Equiv.apply_symm_apply, list_getD_eq_getElem _ _ hi] at h
        exact h.symm
      rw [← hpos_len w i]
      refine hw _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(w.1, i),
        List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi, hwi]), ?_⟩))
      simp
    · intro hcard cl hcl
      rw [annListToTwoCNF, List.mem_append] at hcl
      simp only [List.mem_flatMap] at hcl
      rcases hcl with ⟨⟨w, i⟩, hwi, hcl⟩ | ⟨_, _, _, _, hcl⟩
      · dsimp only at hwi hcl
        have hwi' : G.distinctVertices[i]? = some w := List.mem_zipIdx_iff_getElem?.mp hwi
        obtain ⟨hi, hw_eq⟩ := List.getElem?_eq_some_iff.mp hwi'
        have hwV : w ∈ G.vertices := G.mem_distinctVertices.mp (hw_eq ▸ List.getElem_mem hi)
        rcases List.mem_append.mp hcl with hmain | hunit
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
          rcases hmain with rfl | rfl | rfl | rfl
          · rw [hpos_len ⟨w, hwV⟩ i]; exact hcard ⟨w, hwV⟩
          · simp
          · simp
          · simp
        · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hunit
          split_ifs at hc
          · simp at hc
          · simp only [List.mem_singleton] at hc; subst hc; simp
      · split_ifs at hcl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
          rcases hcl with rfl | rfl | rfl <;> simp
        · simp at hcl
  rw [hwidth_iff]
  refine and_congr_right fun _ ↦ ?_
  let eqv := G.vertexEquiv
  let n := G.distinctVertices.length
  constructor
  · rintro ⟨σ, hσ⟩
    have heval := (CNF.eval_eq_true_iff _ _).mp hσ
    let pick (i : Fin n) : SCSLabel :=
      if σ (colVar 0 i.1) then .A else if σ (colVar 1 i.1) then .B else .S
    have hpick_spec : ∀ i : Fin n,
        pick i ∈ p (eqv i) ∧ σ (colVar (labelToNat (pick i)) i.1) = true := by
      intro i
      let w := eqv i
      have hwi : G.distinctVertices[i.1] = w.1 := by
        have h := G.vertexEquiv_apply i
        rw [list_getD_eq_getElem _ _ i.2] at h; exact h.symm
      have hvtx : ∀ cl ∈
          (let pos : Clause ℕ :=
            ([0, 1, 2] : List ℕ).filterMap fun c ↦
              if s.any (fun q ↦ decide (q.1 = w.1) && decide (q.2 = c)) then
                some (colVar c i.1, true)
              else none
          let units : CNF ℕ :=
            ([0, 1, 2] : List ℕ).flatMap fun c ↦
              if s.any (fun q ↦ decide (q.1 = w.1) && decide (q.2 = c)) then []
              else [[(colVar c i.1, false)]]
          [pos,
           [(colVar 0 i.1, false), (colVar 1 i.1, false)],
           [(colVar 0 i.1, false), (colVar 2 i.1, false)],
           [(colVar 1 i.1, false), (colVar 2 i.1, false)]] ++ units), cl.eval σ = true :=
        fun cl hcl ↦ heval cl (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(w.1, i.1),
          List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem i.2, hwi]), hcl⟩))
      have hpos := hvtx _ (List.mem_append_left _ (List.mem_cons_self))
      have himp : ∀ c : SCSLabel, σ (colVar (labelToNat c) i.1) = true → c ∈ p w := by
        intro c htrue
        by_contra hnc
        have hany_f : (s.any fun q ↦ decide (q.1 = w.1) && decide (q.2 = labelToNat c)) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hnc ((hany_iff w c).mp ht)
        have hmem_u : [(colVar (labelToNat c) i.1, false)] ∈
            (([0, 1, 2] : List ℕ).flatMap fun d ↦
              if s.any (fun q ↦ decide (q.1 = w.1) && decide (q.2 = d)) then []
              else [[(colVar d i.1, false)]]) := by
          refine List.mem_flatMap.mpr ⟨labelToNat c, by cases c <;> simp, ?_⟩
          simp [hany_f]
        have hu_ev := hvtx _ (List.mem_append_right _ hmem_u)
        simp [Clause.eval, Literal.eval, htrue] at hu_ev
      have hex_tr : σ (colVar 0 i.1) = true ∨ σ (colVar 1 i.1) = true ∨
          σ (colVar 2 i.1) = true := by
        rw [Clause.eval, List.any_eq_true] at hpos
        obtain ⟨lit, hlit, hlev⟩ := hpos
        rw [List.mem_filterMap] at hlit
        obtain ⟨c, hc012, hsome⟩ := hlit
        split_ifs at hsome
        simp only [Option.some.injEq] at hsome
        subst hsome
        simp only [Literal.eval, beq_true] at hlev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc012
        rcases hc012 with rfl | rfl | rfl
        · exact Or.inl hlev
        · exact Or.inr (Or.inl hlev)
        · exact Or.inr (Or.inr hlev)
      dsimp only [pick]
      cases s0 : σ (colVar 0 i.1)
      · cases s1 : σ (colVar 1 i.1)
        · have s2 : σ (colVar 2 i.1) = true := by
            rcases hex_tr with h | h | h
            · exact (Bool.false_ne_true (s0.symm.trans h)).elim
            · exact (Bool.false_ne_true (s1.symm.trans h)).elim
            · exact h
          exact ⟨himp .S s2, s2⟩
        · exact ⟨himp .B s1, s1⟩
      · exact ⟨himp .A s0, s0⟩
    refine ⟨fun w ↦ pick (eqv.symm w), (satisfies_annotationTo32CSP_iff _ _ _).mpr ⟨fun w ↦ ?_, ?_⟩⟩
    · simpa using (hpick_spec (eqv.symm w)).1
    · intro u w hadj
      let i := eqv.symm u; let j := eqv.symm w
      have hui : G.distinctVertices[i.1] = u.1 := by
        have h := G.vertexEquiv_apply i
        rw [Equiv.apply_symm_apply, list_getD_eq_getElem _ _ i.2] at h; exact h.symm
      have hwj : G.distinctVertices[j.1] = w.1 := by
        have h := G.vertexEquiv_apply j
        rw [Equiv.apply_symm_apply, list_getD_eq_getElem _ _ j.2] at h; exact h.symm
      have hadjB : G.adjBool G.distinctVertices[i.1] G.distinctVertices[j.1] = true := by
        rw [G.adjBool_eq_true_iff, hui, hwj]; exact hadj
      have hpair : ∀ cl ∈ ([[ (colVar 0 i.1, false), (colVar 1 j.1, false) ],
          [ (colVar 1 i.1, false), (colVar 0 j.1, false) ],
          [ (colVar 2 i.1, false), (colVar 2 j.1, false) ]] : CNF ℕ), cl.eval σ = true :=
        fun cl hcl ↦ heval cl (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨(G.distinctVertices[i.1], i.1),
            List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.2),
            List.mem_flatMap.mpr ⟨(G.distinctVertices[j.1], j.1),
              List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.2),
              by simpa [hadjB] using hcl⟩⟩))
      have hi_tr := (hpick_spec i).2; have hj_tr := (hpick_spec j).2
      change (pick i).compatible (pick j) = true
      cases hpi : pick i <;> cases hpj : pick j <;> simp only [hpi, hpj, labelToNat_A,
        labelToNat_B, labelToNat_S] at hi_tr hj_tr
      · rfl
      · have hcl := hpair [(colVar 0 i.1, false), (colVar 1 j.1, false)] (by simp)
        simp [Clause.eval, Literal.eval, hi_tr, hj_tr] at hcl
      · rfl
      · have hcl := hpair [(colVar 1 i.1, false), (colVar 0 j.1, false)] (by simp)
        simp [Clause.eval, Literal.eval, hi_tr, hj_tr] at hcl
      · rfl
      · rfl
      · rfl
      · rfl
      · have hcl := hpair [(colVar 2 i.1, false), (colVar 2 j.1, false)] (by simp)
        simp [Clause.eval, Literal.eval, hi_tr, hj_tr] at hcl
  · rintro ⟨ℓ, hsat⟩
    obtain ⟨hm, hc⟩ := (satisfies_annotationTo32CSP_iff G.induced p ℓ).mp hsat
    let labelAt (i : ℕ) : SCSLabel :=
      if hi : i < n then ℓ (eqv ⟨i, hi⟩) else .A
    let σ (x : ℕ) : Bool := decide (labelToNat (labelAt (x / 3)) = x % 3)
    have hσ (c i : ℕ) (hlt : c < 3) :
        σ (colVar c i) = decide (labelToNat (labelAt i) = c) := by
      dsimp only [σ]
      rw [colVar_div_three hlt, colVar_mod_three hlt]
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr fun cl hcl ↦ ?_⟩
    rw [annListToTwoCNF, List.mem_append] at hcl
    simp only [List.mem_flatMap] at hcl
    rcases hcl with ⟨⟨w, i⟩, hwi, hcl⟩ | ⟨⟨u, i⟩, hui, ⟨w, j⟩, hwj, hcl⟩
    · dsimp only at hwi hcl
      have hwi' : G.distinctVertices[i]? = some w := List.mem_zipIdx_iff_getElem?.mp hwi
      obtain ⟨hi, hw_eq⟩ := List.getElem?_eq_some_iff.mp hwi'
      have heqv_i : (eqv ⟨i, hi⟩).1 = w := by
        rw [G.vertexEquiv_apply, list_getD_eq_getElem _ _ hi, hw_eq]
      have hli : labelAt i = ℓ (eqv ⟨i, hi⟩) := dite_eq_left hi
      have hmem_p : ℓ (eqv ⟨i, hi⟩) ∈ p (eqv ⟨i, hi⟩) := hm (eqv ⟨i, hi⟩)
      have hb0 : (s.any fun q ↦ decide (q.1 = w) && decide (q.2 = 0)) =
          decide (SCSLabel.A ∈ p (eqv ⟨i, hi⟩)) :=
        Bool.eq_iff_iff.mpr (by
          rw [← heqv_i]; exact (hany_iff (eqv ⟨i, hi⟩) .A).trans decide_eq_true_iff.symm)
      have hb1 : (s.any fun q ↦ decide (q.1 = w) && decide (q.2 = 1)) =
          decide (SCSLabel.B ∈ p (eqv ⟨i, hi⟩)) :=
        Bool.eq_iff_iff.mpr (by
          rw [← heqv_i]; exact (hany_iff (eqv ⟨i, hi⟩) .B).trans decide_eq_true_iff.symm)
      have hb2 : (s.any fun q ↦ decide (q.1 = w) && decide (q.2 = 2)) =
          decide (SCSLabel.S ∈ p (eqv ⟨i, hi⟩)) :=
        Bool.eq_iff_iff.mpr (by
          rw [← heqv_i]; exact (hany_iff (eqv ⟨i, hi⟩) .S).trans decide_eq_true_iff.symm)
      rcases List.mem_append.mp hcl with hmain | hunit
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
        rcases hmain with rfl | rfl | rfl | rfl
        · rw [Clause.eval, List.any_eq_true]
          refine ⟨(colVar (labelToNat (ℓ (eqv ⟨i, hi⟩))) i, true), ?_, ?_⟩
          · rw [List.mem_filterMap]
            refine ⟨labelToNat (ℓ (eqv ⟨i, hi⟩)), by cases ℓ (eqv ⟨i, hi⟩) <;> simp, ?_⟩
            have hany_t : (s.any fun q ↦ decide (q.1 = w) &&
                decide (q.2 = labelToNat (ℓ (eqv ⟨i, hi⟩)))) = true := by
              rw [← heqv_i]; exact (hany_iff (eqv ⟨i, hi⟩) _).mpr hmem_p
            simp [hany_t]
          · have hlt3 : labelToNat (ℓ (eqv ⟨i, hi⟩)) < 3 := by
              cases ℓ (eqv ⟨i, hi⟩) <;> decide
            rw [Literal.eval, hσ _ i hlt3, hli]
            simp
        · simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
          rw [hσ 0 i (by decide), hσ 1 i (by decide)]
          cases hval : labelAt i <;> simp
        · simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
          rw [hσ 0 i (by decide), hσ 2 i (by decide)]
          cases hval : labelAt i <;> simp
        · simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
          rw [hσ 1 i (by decide), hσ 2 i (by decide)]
          cases hval : labelAt i <;> simp
      · obtain ⟨c, hc012, hcu⟩ := List.mem_flatMap.mp hunit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc012
        rcases hc012 with rfl | rfl | rfl
        · rw [hb0] at hcu; split_ifs at hcu with hm0
          · simp at hcu
          · simp only [List.mem_singleton] at hcu; subst hcu
            simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
            rw [hσ 0 i (by decide), hli]
            have hne : ℓ (eqv ⟨i, hi⟩) ≠ .A := fun h ↦ hm0 (decide_eq_true (h ▸ hmem_p))
            cases hval : ℓ (eqv ⟨i, hi⟩) <;> first | exact (hne hval).elim | rfl
        · rw [hb1] at hcu; split_ifs at hcu with hm1
          · simp at hcu
          · simp only [List.mem_singleton] at hcu; subst hcu
            simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
            rw [hσ 1 i (by decide), hli]
            have hne : ℓ (eqv ⟨i, hi⟩) ≠ .B := fun h ↦ hm1 (decide_eq_true (h ▸ hmem_p))
            cases hval : ℓ (eqv ⟨i, hi⟩) <;> first | exact (hne hval).elim | rfl
        · rw [hb2] at hcu; split_ifs at hcu with hm2
          · simp at hcu
          · simp only [List.mem_singleton] at hcu; subst hcu
            simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
            rw [hσ 2 i (by decide), hli]
            have hne : ℓ (eqv ⟨i, hi⟩) ≠ .S := fun h ↦ hm2 (decide_eq_true (h ▸ hmem_p))
            cases hval : ℓ (eqv ⟨i, hi⟩) <;> first | exact (hne hval).elim | rfl
    · dsimp only at hui hwj hcl
      have hui' : G.distinctVertices[i]? = some u := List.mem_zipIdx_iff_getElem?.mp hui
      have hwj' : G.distinctVertices[j]? = some w := List.mem_zipIdx_iff_getElem?.mp hwj
      obtain ⟨hi, hu_eq⟩ := List.getElem?_eq_some_iff.mp hui'
      obtain ⟨hj, hw_eq⟩ := List.getElem?_eq_some_iff.mp hwj'
      split_ifs at hcl with hadjB
      · have hadj_ind : G.induced.Adj (eqv ⟨i, hi⟩) (eqv ⟨j, hj⟩) := by
          rw [Cslib.Complexity.Graph.induced_adj, G.vertexEquiv_apply, G.vertexEquiv_apply,
            list_getD_eq_getElem _ _ hi, list_getD_eq_getElem _ _ hj, hu_eq, hw_eq]
          exact (G.adjBool_eq_true_iff u w).mp hadjB
        have hcomp := hc hadj_ind
        have hli : labelAt i = ℓ (eqv ⟨i, hi⟩) := dite_eq_left hi
        have hlj : labelAt j = ℓ (eqv ⟨j, hj⟩) := dite_eq_left hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl
        · simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
          rw [hσ 0 i (by decide), hσ 1 j (by decide), hli, hlj]
          cases ha : ℓ (eqv ⟨i, hi⟩) <;> cases hb : ℓ (eqv ⟨j, hj⟩) <;>
            first | (rw [ha, hb] at hcomp; exact Bool.false_ne_true hcomp |>.elim) | rfl
        · simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
          rw [hσ 1 i (by decide), hσ 0 j (by decide), hli, hlj]
          cases ha : ℓ (eqv ⟨i, hi⟩) <;> cases hb : ℓ (eqv ⟨j, hj⟩) <;>
            first | (rw [ha, hb] at hcomp; exact Bool.false_ne_true hcomp |>.elim) | rfl
        · simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
          rw [hσ 2 i (by decide), hσ 2 j (by decide), hli, hlj]
          cases ha : ℓ (eqv ⟨i, hi⟩) <;> cases hb : ℓ (eqv ⟨j, hj⟩) <;>
            first | (rw [ha, hb] at hcomp; exact Bool.false_ne_true hcomp |>.elim) | rfl
      · simp at hcl

/-- **Theorem 20 (Algorithmic Correctness on All `δ ≥ n / 2` Graphs)**
(`thrm:halfDegreePolyAlgo`, `scsminimumdegreecn.tex:102-108`): for every encoded graph `G` with
`(G.numVertices : ℝ) / 2 ≤ (G.minDeg : ℝ)`, the polynomial-time algorithm `solveHalfDeg G` returns
`true` if and only if `G ∈ StableCutset`. -/
theorem solveHalfDeg_eq_true_iff_of_half_minDeg (G : Cslib.Complexity.Graph)
    (hdeg : (Graph.numVertices G : ℝ) / 2 ≤ (Graph.minDeg G : ℝ)) :
    solveHalfDeg G = true ↔ G ∈ StableCutset := by
  have hdeg_ind : (Fintype.card {w // w ∈ G.vertices} : ℝ) / 2 ≤ (G.induced.minDegree : ℝ) := by
    rw [card_induced_eq_numVertices]; exact hdeg
  by_cases hneV : Nonempty {w // w ∈ G.vertices}
  · have hconn : G.induced.Connected := @connected_of_half_minDegree _ _ hneV _ _ hdeg_ind
    rw [mem_StableCutset_iff, hasStableCutset_iff_hasAnnotatedSCS_full hconn]
    simp only [solveHalfDeg, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true, G.mem_distinctVertices]
    constructor
    · rintro ⟨u, huV, v, hvV, ⟨huv, hadjB⟩, hnonempty, htwo⟩
      let u' : {w // w ∈ G.vertices} := ⟨u, huV⟩
      let v' : {w // w ∈ G.vertices} := ⟨v, hvV⟩
      have hsat_iff := solve_annListToTwoCNF_iff G (applyRules G.induced (seedAB u' v'))
        (saturateList G (seedABList G u v)) (mem_saturateList_iff G (u := u') (v := v'))
      obtain ⟨_, ℓ, hsat⟩ := hsat_iff.mp htwo
      obtain ⟨hm, hc⟩ := (satisfies_annotationTo32CSP_iff _ _ ℓ).mp hsat
      have hne' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
      have hlu : ℓ u' = .A := by
        have h1 := applyRules_subset G.induced (seedAB u' v') u' (hm u')
        rwa [seedAB_left hne', Finset.mem_singleton] at h1
      have hlv : ℓ v' = .B := by
        have h1 := applyRules_subset G.induced (seedAB u' v') v' (hm v')
        rwa [seedAB_right, Finset.mem_singleton] at h1
      exact ⟨ℓ, fun _ ↦ mem_fullAnnotation _ _, hc, ⟨u', hlu⟩, ⟨v', hlv⟩,
        exists_S_of_connected_of_compatible hconn hc ⟨u', hlu⟩ ⟨v', hlv⟩⟩
    · rintro ⟨ℓ, hℓ⟩
      obtain ⟨u', hu'⟩ := hℓ.exists_A
      obtain ⟨v', hv'⟩ := hℓ.exists_B
      have huv' : u' ≠ v' := fun h ↦ by subst h; exact SCSLabel.noConfusion (hu'.symm.trans hv')
      have hnadj' : ¬ G.induced.Adj u' v' := fun hadj ↦ by
        have hc := hℓ.adj_compatible hadj
        rw [hu', hv'] at hc; simp at hc
      have hadjB : G.adjBool u'.1 v'.1 = false := (G.adjBool_eq_false_iff _ _).mpr hnadj'
      have hvalid_seed : IsValidSCSLabelling G.induced (seedAB u' v') ℓ := by
        refine ⟨fun w ↦ ?_, hℓ.adj_compatible, hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩
        by_cases hwv : w = v'
        · subst hwv; simp [hv']
        · by_cases hwu : w = u'
          · subst hwu; rw [seedAB_left huv']; simp [hu']
          · rw [seedAB_of_ne hwu hwv]; exact mem_fullAnnotation _ _
      have hvalid_p : IsValidSCSLabelling G.induced (applyRules G.induced (seedAB u' v')) ℓ :=
        (isValidSCSLabelling_applyRules_iff G.induced (seedAB u' v') ℓ).mpr hvalid_seed
      have hne_p : ∀ w : {x // x ∈ G.vertices}, applyRules G.induced (seedAB u' v') w ≠ ∅ :=
        fun w h0 ↦ Finset.notMem_empty _ (h0 ▸ hvalid_p.mem_possible w)
      have hle2 := polyAlg_all_le_two_labels G.induced hdeg_ind huv' hnadj' hne_p
      have hsat_iff := solve_annListToTwoCNF_iff G (applyRules G.induced (seedAB u' v'))
        (saturateList G (seedABList G u'.1 v'.1)) (mem_saturateList_iff G (u := u') (v := v'))
      refine ⟨u'.1, u'.2, v'.1, v'.2, ⟨Subtype.coe_ne_coe.mpr huv', hadjB⟩, fun w hwV ↦ ?_,
        hsat_iff.mpr ⟨hle2, ℓ, (satisfies_annotationTo32CSP_iff _ _ ℓ).mpr
          ⟨hvalid_p.mem_possible, hvalid_p.adj_compatible⟩⟩⟩
      exact ⟨(w, labelToNat (ℓ ⟨w, hwV⟩)),
        (mem_saturateList_iff G (u := u') (v := v') _).mpr
          ⟨hwV, ℓ ⟨w, hwV⟩, rfl, hvalid_p.mem_possible ⟨w, hwV⟩⟩, rfl⟩
  · have _ : IsEmpty {w // w ∈ G.vertices} := not_nonempty_iff.mp hneV
    have hsub : Subsingleton {w // w ∈ G.vertices} := inferInstance
    have hVnil : G.distinctVertices = [] := by
      rcases h : G.distinctVertices with _ | ⟨x, xs⟩
      · rfl
      · exact (hneV ⟨x, G.mem_distinctVertices.mp (h ▸ List.mem_cons_self)⟩).elim
    simp [solveHalfDeg, hVnil, mem_StableCutset_iff,
      @PaperLib.SimpleGraph.not_hasStableCutset_of_subsingleton _ _ hsub]

private theorem hasHalfMinDegBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    hasHalfMinDegBool G = true ↔ Graph.numVertices G ≤ 2 * Graph.minDeg G := by
  simp only [hasHalfMinDegBool, List.all_eq_true, decide_eq_true_eq]
  have hdeg_eq : ∀ (u : ℕ) (hu : u ∈ G.distinctVertices),
      (G.distinctVertices.countP fun w ↦ G.adjBool u w) =
        G.induced.degree ⟨u, G.mem_distinctVertices.mp hu⟩ := by
    intro u hu
    let u' : {w // w ∈ G.vertices} := ⟨u, G.mem_distinctVertices.mp hu⟩
    rw [List.countP_eq_length_filter]
    have hnodup : (G.distinctVertices.filter fun w ↦ G.adjBool u w).Nodup :=
      G.nodup_distinctVertices.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    have hcard_map : (G.induced.neighborFinset u').card =
        ((G.induced.neighborFinset u').map (Function.Embedding.subtype _)).card :=
      (Finset.card_map _).symm
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hcard_map]
    congr 1
    ext w
    simp only [List.mem_toFinset, List.mem_filter, G.mem_distinctVertices, G.adjBool_eq_true_iff,
      Finset.mem_map, Function.Embedding.coe_subtype, _root_.SimpleGraph.mem_neighborFinset,
      Cslib.Complexity.Graph.induced_adj]
    exact ⟨fun ⟨hwV, hadj⟩ ↦ ⟨⟨w, hwV⟩, hadj, rfl⟩,
      fun ⟨⟨w', hw'V⟩, hadj, heq⟩ ↦ by subst heq; exact ⟨hw'V, hadj⟩⟩
  by_cases hV : G.distinctVertices = []
  · have hnum : Graph.numVertices G = 0 := by change G.distinctVertices.length = 0; simp [hV]
    simp [hnum, hV]
  · obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil G.distinctVertices hV
    have _ : Nonempty {w // w ∈ G.vertices} := ⟨⟨u₀, G.mem_distinctVertices.mp hu₀⟩⟩
    obtain ⟨v_min, hv_min⟩ := G.induced.exists_minimal_degree_vertex
    constructor
    · intro hall
      have hv_DV : v_min.1 ∈ G.distinctVertices := G.mem_distinctVertices.mpr v_min.2
      have h1 := hall v_min.1 hv_DV
      rwa [hdeg_eq v_min.1 hv_DV, ← hv_min] at h1
    · intro hle u hu
      rw [hdeg_eq u hu]
      exact hle.trans (Nat.mul_le_mul_left 2 (G.induced.minDegree_le_degree _))

/-- **Theorem 20 (`Cslib.Complexity.P` Complexity-Class Form)** (`thrm:halfDegreePolyAlgo`,
`scsminimumdegreecn.tex:102-104`): `StableCutsetHalfDeg` belongs to `Cslib.Complexity.P` under
`Cslib.Complexity.encGraph`. -/
theorem StableCutsetHalfDeg_mem_P :
    StableCutsetHalfDeg ∈ Cslib.Complexity.P Cslib.Complexity.encGraph := by
  refine ⟨fun G ↦ hasHalfMinDegBool G && solveHalfDeg G, by fun_prop, fun G ↦ ?_⟩
  simp only [StableCutsetHalfDeg, Set.mem_ofPred_eq, Bool.and_eq_true,
    hasHalfMinDegBool_eq_true_iff]
  refine and_congr_right fun hle ↦ ?_
  have hreal : (Graph.numVertices G : ℝ) / 2 ≤ (Graph.minDeg G : ℝ) := by
    have : (Graph.numVertices G : ℝ) ≤ ((2 * Graph.minDeg G : ℕ) : ℝ) := Nat.cast_le.mpr hle
    push_cast at this; linarith
  exact (solveHalfDeg_eq_true_iff_of_half_minDeg G hreal).symm


end Papers.arxiv_2510_09432
