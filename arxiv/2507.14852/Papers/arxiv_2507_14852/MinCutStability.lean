module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rivka Gitik, Alejandro Cohen, "Variable
   Min-Cut Max-Flow Bounds and Algorithms in Finite Regime", arXiv:2507.14852 (v1),
   https://arxiv.org/abs/2507.14852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2507_14852.NetworkModel
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flow
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Stability of Minimum Cuts under Link Variance

This module formalizes Section V of Gitik and Cohen, *Variable Min-Cut Max-Flow Bounds and
Algorithms in Finite Regime* (`arXiv:2507.14852v1`), covering minimum-cut equivalence, the
exponential family of distinct minimum cuts on parallel two-hop paths, stability definitions,
stable throughput bounds, exact adversarial characterization, edge-disjoint path sufficiency,
the $O(|E|^2)$ pairwise bottleneck verification algorithm, and general-graph counterexamples.

## Main declarations

* `Papers.arxiv_2507_14852.AreCutEdgesEquivalent`, `AreCutEdgesDistinct`: Cut-edge
  equivalence and distinctness across realizations.
* `Papers.arxiv_2507_14852.diamondGraph`, `diamondRealization`, `exponential_distinct_minCuts`:
  The `(n + 2)`-vertex, `(2 * n)`-edge parallel two-hop diamond network admitting `2 ^ n`
  distinct minimum cuts across valid uniform-interval realizations.
* `Papers.arxiv_2507_14852.IsMinCutStable`, `IsStrictlyMinCutStable`: Minimum-cut stability
  and strict uniqueness of the minimum-cut edge set across all valid realizations.
* `Papers.arxiv_2507_14852.etaMaxStable`, `etaMinStable`,
  `etaMinStable_le_realized_cut_le_etaMaxStable`, `etaMax_le_etaMaxStable`,
  `etaMin_le_etaMinStable`, `stable_etaMax_lt_etaMaxStable_counterexample`: Stable throughput
  formulas, exact aggregate-deviation and single-edge bounds, and concrete counterexamples
  showing infima over cuts can lie strictly below `etaMaxStable` and `etaMinStable` even under
  strict stability.
* `Papers.arxiv_2507_14852.adversarialRate`, `adversarial_minCut_characterization`: Necessary
  and sufficient characterization of stability on general graphs via the adversarial realization.
* `Papers.arxiv_2507_14852.disjointPaths_bottleNeck_stable`, `verifyStabilityCheck`,
  `verifyStabilityCheckSteps_le_sq`, `verifyStabilityCheck_implies_stable_of_disjointPaths`:
  Edge-disjoint path bottleneck sufficiency and its $O(|E|^2)$ verification check.
* `Papers.arxiv_2507_14852.stability_not_implies_path_bottleneck`,
  `path_bottleneck_not_implies_stability`: General-graph counterexamples separating stability from
  the per-path bottleneck condition.

## Source correspondence

* `main.tex`, Section V:
  Cut equivalence (L265–267), exponential minimum cuts and Fig. 1 (L269–281), stability
  `\ref{def:stability}` (L287–290), stable bounds `\ref{etaMaxStable}`, `\ref{etaMimStable}`
  (L294–307), stability verification algorithm (L312–318).

## Formalization Notes

* Equations `\ref{etaMaxStable}`–`\ref{etaMimStable}` (L294–307): First, `etaMaxStable` and
  `etaMinStable` bound realizations whose *aggregate* deviation on `C₀` is at most
  `√(∑ var) / ∑ RTT`, not arbitrary box realizations `r e ∈ [normMinRate 1, normMaxRate 1]`
  when `|C₀| ≥ 2` (we prove `[etaMinStable, etaMaxStable] ⊆ [∑ normMin, ∑ normMax]` and a
  strict counterexample). Second, even when `C₀` is strictly stable, minimizing `etaMaxStable`
  or `etaMinStable` over all cuts can yield values strictly smaller than at `C₀`
  (`stable_etaMax_lt_etaMaxStable_counterexample`, `stable_etaMin_lt_etaMinStable_counterexample`).
* General-graph bottleneck claims (L304, L312–318): On general (non-edge-disjoint) topologies,
  strict stability does not imply the path-bottleneck condition `hi e_i ≤ lo e_j`
  (`stability_not_implies_path_bottleneck`), and the path-bottleneck condition on all simple
  $s$–$d$ paths does not imply stability (`path_bottleneck_not_implies_stability`).
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2507_14852

section EquivalenceAndDistinctness

variable {V : Type*}

/-- Two $s$–$d$ cut vertex sides `S₁` and `S₂` are cut-edge equivalent when they induce the exact
same finite set of crossing edges in `G`. -/
def AreCutEdgesEquivalent (G : SimpleGraph V) [Fintype G.edgeSet] (S₁ S₂ : Finset V) : Prop :=
  cutEdges G S₁ = cutEdges G S₂

theorem areCutEdgesEquivalent_def (G : SimpleGraph V) [Fintype G.edgeSet] (S₁ S₂ : Finset V) :
    AreCutEdgesEquivalent G S₁ S₂ ↔ cutEdges G S₁ = cutEdges G S₂ := Iff.rfl

theorem areCutEdgesEquivalent_iff (G : SimpleGraph V) [Fintype G.edgeSet] (S₁ S₂ : Finset V) :
    AreCutEdgesEquivalent G S₁ S₂ ↔ ∀ e, e ∈ cutEdges G S₁ ↔ e ∈ cutEdges G S₂ :=
  Finset.ext_iff

theorem areCutEdgesEquivalent_refl (G : SimpleGraph V) [Fintype G.edgeSet] (S : Finset V) :
    AreCutEdgesEquivalent G S S := by rw [areCutEdgesEquivalent_def]

theorem areCutEdgesEquivalent_symm {G : SimpleGraph V} [Fintype G.edgeSet] {S₁ S₂ : Finset V}
    (h : AreCutEdgesEquivalent G S₁ S₂) : AreCutEdgesEquivalent G S₂ S₁ := h.symm

theorem areCutEdgesEquivalent_trans {G : SimpleGraph V} [Fintype G.edgeSet] {S₁ S₂ S₃ : Finset V}
    (h₁₂ : AreCutEdgesEquivalent G S₁ S₂) (h₂₃ : AreCutEdgesEquivalent G S₂ S₃) :
    AreCutEdgesEquivalent G S₁ S₃ := h₁₂.trans h₂₃

theorem areCutEdgesEquivalent_equivalence (G : SimpleGraph V) [Fintype G.edgeSet] :
    Equivalence (AreCutEdgesEquivalent G) :=
  ⟨areCutEdgesEquivalent_refl G, fun h ↦ areCutEdgesEquivalent_symm h,
    fun h₁ h₂ ↦ areCutEdgesEquivalent_trans h₁ h₂⟩

/-- Two cut sides `S₁` and `S₂` have distinct cut-edge sets in `G`. -/
def AreCutEdgesDistinct (G : SimpleGraph V) [Fintype G.edgeSet] (S₁ S₂ : Finset V) : Prop :=
  ¬ AreCutEdgesEquivalent G S₁ S₂

theorem areCutEdgesDistinct_iff (G : SimpleGraph V) [Fintype G.edgeSet] (S₁ S₂ : Finset V) :
    AreCutEdgesDistinct G S₁ S₂ ↔ cutEdges G S₁ ≠ cutEdges G S₂ := Iff.rfl

end EquivalenceAndDistinctness

section ExponentialMinCuts

/-- Intermediate vertex `k + 2` in `diamondGraph n`. -/
def diamondMidVertex (n : ℕ) (k : Fin n) : Fin (n + 2) := ⟨k.val + 2, by omega⟩

theorem diamondMidVertex_val (n : ℕ) (k : Fin n) : (diamondMidVertex n k).val = k.val + 2 := by rfl

private lemma fin_one_val_add_two (n : ℕ) : (1 : Fin (n + 2)).val = 1 :=
  Nat.mod_eq_of_lt (a := 1) (by omega)

lemma diamondMidVertex_ne_zero (n : ℕ) (k : Fin n) : diamondMidVertex n k ≠ 0 := fun h ↦ by
  have hv := congr_arg Fin.val h; rw [diamondMidVertex_val, Fin.val_zero] at hv; omega

lemma diamondMidVertex_ne_one (n : ℕ) (k : Fin n) : diamondMidVertex n k ≠ 1 := fun h ↦ by
  have hv := congr_arg Fin.val h; rw [diamondMidVertex_val, fin_one_val_add_two] at hv; omega

lemma diamondMidVertex_injective (n : ℕ) : Function.Injective (diamondMidVertex n) := fun k j h ↦ by
  ext; have hv := congr_arg Fin.val h; rw [diamondMidVertex_val, diamondMidVertex_val] at hv; omega

lemma zero_ne_one_fin_add_two (n : ℕ) : (0 : Fin (n + 2)) ≠ 1 := fun h ↦ by
  have hv := congr_arg Fin.val h; rw [Fin.val_zero, fin_one_val_add_two] at hv; omega

/-- Source-side edge `s(0, k + 2)` of the `k`-th two-hop path in `diamondGraph n`. -/
def diamondSrcEdge (n : ℕ) (k : Fin n) : Sym2 (Fin (n + 2)) := s(0, diamondMidVertex n k)

/-- Sink-side edge `s(k + 2, 1)` of the `k`-th two-hop path in `diamondGraph n`. -/
def diamondDstEdge (n : ℕ) (k : Fin n) : Sym2 (Fin (n + 2)) := s(diamondMidVertex n k, 1)

lemma diamondSrcEdge_injective (n : ℕ) : Function.Injective (diamondSrcEdge n) := fun k j h ↦ by
  rw [diamondSrcEdge, diamondSrcEdge, Sym2.eq_iff] at h
  rcases h with ⟨_, hmj⟩ | ⟨h0m, _⟩
  · exact diamondMidVertex_injective n hmj
  · exact False.elim (diamondMidVertex_ne_zero n j h0m.symm)

lemma diamondDstEdge_injective (n : ℕ) : Function.Injective (diamondDstEdge n) := fun k j h ↦ by
  rw [diamondDstEdge, diamondDstEdge, Sym2.eq_iff] at h
  rcases h with ⟨hm, _⟩ | ⟨hm1, _⟩
  · exact diamondMidVertex_injective n hm
  · exact False.elim (diamondMidVertex_ne_one n k hm1)

lemma diamondSrcEdge_ne_diamondDstEdge (n : ℕ) (k j : Fin n) :
    diamondSrcEdge n k ≠ diamondDstEdge n j := fun h ↦ by
  rw [diamondSrcEdge, diamondDstEdge, Sym2.eq_iff] at h
  rcases h with ⟨h0m, _⟩ | ⟨h01, _⟩
  · exact diamondMidVertex_ne_zero n j h0m.symm
  · exact zero_ne_one_fin_add_two n h01

/-- Diamond network (Fig. 1) on `Fin (n + 2)` with source `0`, sink `1`, and `n` parallel
two-hop paths `0 — (k + 2) — 1`. -/
def diamondGraph (n : ℕ) : SimpleGraph (Fin (n + 2)) where
  Adj u v := ((u = 0 ∨ u = 1) ∧ 2 ≤ v.val) ∨ ((v = 0 ∨ v = 1) ∧ 2 ≤ u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    have h1 := fin_one_val_add_two n
    rcases h with ⟨rfl | rfl, hu⟩ | ⟨rfl | rfl, hu⟩ <;>
      simp only [Fin.val_zero, h1] at hu <;> omega⟩

theorem diamondGraph_adj (n : ℕ) (u v : Fin (n + 2)) :
    (diamondGraph n).Adj u v ↔
      ((u = 0 ∨ u = 1) ∧ 2 ≤ v.val) ∨ ((v = 0 ∨ v = 1) ∧ 2 ≤ u.val) := by rfl

instance instDecidableRelDiamondGraphAdj (n : ℕ) : DecidableRel (diamondGraph n).Adj :=
  fun u v ↦ decidable_of_iff _ (diamondGraph_adj n u v).symm

lemma mem_diamondGraph_edgeSet_iff (n : ℕ) (e : Sym2 (Fin (n + 2))) :
    e ∈ (diamondGraph n).edgeSet ↔
      (∃ k : Fin n, e = diamondSrcEdge n k) ∨ (∃ k : Fin n, e = diamondDstEdge n k) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, diamondGraph_adj]
    constructor
    · rintro (⟨hu0 | hu1, hv⟩ | ⟨hv0 | hv1, hu⟩)
      · exact Or.inl ⟨⟨v.val - 2, by omega⟩, by
          rw [diamondSrcEdge, hu0, Sym2.eq_iff]
          exact Or.inl ⟨rfl, Fin.ext (by change v.val = v.val - 2 + 2; omega)⟩⟩
      · exact Or.inr ⟨⟨v.val - 2, by omega⟩, by
          rw [diamondDstEdge, hu1, Sym2.eq_iff]
          exact Or.inr ⟨rfl, Fin.ext (by change v.val = v.val - 2 + 2; omega)⟩⟩
      · exact Or.inl ⟨⟨u.val - 2, by omega⟩, by
          rw [diamondSrcEdge, hv0, Sym2.eq_iff]
          exact Or.inr ⟨Fin.ext (by change u.val = u.val - 2 + 2; omega), rfl⟩⟩
      · exact Or.inr ⟨⟨u.val - 2, by omega⟩, by
          rw [diamondDstEdge, hv1, Sym2.eq_iff]
          exact Or.inl ⟨Fin.ext (by change u.val = u.val - 2 + 2; omega), rfl⟩⟩
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · rw [diamondSrcEdge, Sym2.eq_iff] at hk
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [diamondMidVertex_val]
      · rw [diamondDstEdge, Sym2.eq_iff] at hk
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [diamondMidVertex_val]

theorem diamondGraph_edgeFinset_card (n : ℕ) : (diamondGraph n).edgeFinset.card = 2 * n := by
  classical
  let Ssrc := Finset.univ.image (diamondSrcEdge n)
  let Sdst := Finset.univ.image (diamondDstEdge n)
  have hdisj : Disjoint Ssrc Sdst := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he2
    exact diamondSrcEdge_ne_diamondDstEdge n k j hj.symm
  have heq : (diamondGraph n).edgeFinset = Ssrc ∪ Sdst := by
    ext e; rw [SimpleGraph.mem_edgeFinset, mem_diamondGraph_edgeSet_iff, Finset.mem_union]
    simp only [Ssrc, Sdst, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (diamondSrcEdge_injective n),
    Finset.card_image_of_injective _ (diamondDstEdge_injective n), Finset.card_fin]
  omega

/-- Helper weight function for `diamondRealization`. -/
noncomputable def diamondWeight (n : ℕ) (rMin rMax : ℝ) (A : Finset (Fin n))
    (e : Sym2 (Fin (n + 2))) : ℝ :=
  let := Classical.dec (∃ k : Fin n, e = diamondSrcEdge n k)
  let := Classical.dec (∃ k : Fin n, k ∈ A ∧ e = diamondDstEdge n k)
  if ∃ k : Fin n, e = diamondSrcEdge n k then (rMin + rMax) / 2
  else if ∃ k : Fin n, k ∈ A ∧ e = diamondDstEdge n k then rMin
  else rMax

/-- Edge-supported rate realization on `diamondGraph n` for subset `A : Finset (Fin n)`:
`rMid = (rMin + rMax) / 2` on source-side edges, `rMin` on sink-side edges for `k ∈ A`, and
`rMax` on sink-side edges for `k ∉ A`. -/
noncomputable def diamondRealization (n : ℕ) (rMin rMax : ℝ) (A : Finset (Fin n)) :
    Sym2 (Fin (n + 2)) → ℝ :=
  edgeSupported (diamondGraph n) (diamondWeight n rMin rMax A)

theorem diamondRealization_def (n : ℕ) (rMin rMax : ℝ) (A : Finset (Fin n)) :
    diamondRealization n rMin rMax A =
      edgeSupported (diamondGraph n) (diamondWeight n rMin rMax A) := by rfl

@[simp]
theorem diamondRealization_apply_src (n : ℕ) (rMin rMax : ℝ) (A : Finset (Fin n)) (k : Fin n) :
    diamondRealization n rMin rMax A (diamondSrcEdge n k) = (rMin + rMax) / 2 := by
  classical
  have hmem : diamondSrcEdge n k ∈ (diamondGraph n).edgeSet :=
    (mem_diamondGraph_edgeSet_iff n _).mpr (Or.inl ⟨k, rfl⟩)
  rw [diamondRealization_def, edgeSupported_apply_of_mem _ hmem, diamondWeight]
  have h1 : ∃ j : Fin n, diamondSrcEdge n k = diamondSrcEdge n j := ⟨k, rfl⟩
  simp [h1]

@[simp]
theorem diamondRealization_apply_dst_mem (n : ℕ) (rMin rMax : ℝ) {A : Finset (Fin n)} {k : Fin n}
    (hk : k ∈ A) : diamondRealization n rMin rMax A (diamondDstEdge n k) = rMin := by
  classical
  have hmem : diamondDstEdge n k ∈ (diamondGraph n).edgeSet :=
    (mem_diamondGraph_edgeSet_iff n _).mpr (Or.inr ⟨k, rfl⟩)
  rw [diamondRealization_def, edgeSupported_apply_of_mem _ hmem, diamondWeight]
  have hno : ¬ ∃ j : Fin n, diamondDstEdge n k = diamondSrcEdge n j := by
    rintro ⟨j, hj⟩; exact diamondSrcEdge_ne_diamondDstEdge n j k hj.symm
  have h2 : ∃ j : Fin n, j ∈ A ∧ diamondDstEdge n k = diamondDstEdge n j := ⟨k, hk, rfl⟩
  simp [hno, h2]

@[simp]
theorem diamondRealization_apply_dst_not_mem (n : ℕ) (rMin rMax : ℝ) {A : Finset (Fin n)}
    {k : Fin n} (hk : k ∉ A) : diamondRealization n rMin rMax A (diamondDstEdge n k) = rMax := by
  classical
  have hmem : diamondDstEdge n k ∈ (diamondGraph n).edgeSet :=
    (mem_diamondGraph_edgeSet_iff n _).mpr (Or.inr ⟨k, rfl⟩)
  rw [diamondRealization_def, edgeSupported_apply_of_mem _ hmem, diamondWeight]
  have hno : ¬ ∃ j : Fin n, diamondDstEdge n k = diamondSrcEdge n j := by
    rintro ⟨j, hj⟩; exact diamondSrcEdge_ne_diamondDstEdge n j k hj.symm
  have hno2 : ¬ ∃ j : Fin n, j ∈ A ∧ diamondDstEdge n k = diamondDstEdge n j := by
    rintro ⟨j, hjA, hj⟩; exact hk ((diamondDstEdge_injective n hj) ▸ hjA)
  simp [hno, hno2]

theorem diamondRealization_isValidRealization (n : ℕ) {rMin rMax : ℝ} (h : rMin ≤ rMax)
    (A : Finset (Fin n)) :
    IsValidRealization (diamondGraph n) (fun _ ↦ rMin) (fun _ ↦ rMax)
      (diamondRealization n rMin rMax A) := by
  rw [diamondRealization_def]
  refine isValidRealization_edgeSupported fun e he ↦ ?_
  have hw : diamondWeight n rMin rMax A e = diamondRealization n rMin rMax A e :=
    (edgeSupported_apply_of_mem _ he).symm
  rw [hw]
  rcases (mem_diamondGraph_edgeSet_iff n e).mp he with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [diamondRealization_apply_src]; constructor <;> linarith
  · by_cases hk : k ∈ A
    · rw [diamondRealization_apply_dst_mem n rMin rMax (A := A) hk]; exact ⟨le_rfl, h⟩
    · rw [diamondRealization_apply_dst_not_mem n rMin rMax (A := A) hk]; exact ⟨h, le_rfl⟩

/-- The minimum-cut vertex side `insert 0 (A.image (diamondMidVertex n))` corresponding to `A`. -/
def diamondMinCutSide (n : ℕ) (A : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  insert 0 (A.image (diamondMidVertex n))

theorem diamondMinCutSide_def (n : ℕ) (A : Finset (Fin n)) :
    diamondMinCutSide n A = insert 0 (A.image (diamondMidVertex n)) := by rfl

lemma mem_diamondMinCutSide_mid_iff (n : ℕ) (A : Finset (Fin n)) (k : Fin n) :
    diamondMidVertex n k ∈ diamondMinCutSide n A ↔ k ∈ A := by
  rw [diamondMinCutSide_def, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (hk | ⟨j, hj, hkj⟩)
    · exact False.elim (diamondMidVertex_ne_zero n k hk)
    · exact (diamondMidVertex_injective n hkj) ▸ hj
  · intro hk; exact Or.inr ⟨k, hk, rfl⟩

theorem diamondMinCutSide_isAdmissibleCut (n : ℕ) (A : Finset (Fin n)) :
    IsAdmissibleCut (0 : Fin (n + 2)) 1 (diamondMinCutSide n A) := by
  rw [isAdmissibleCut_iff, diamondMinCutSide_def]
  refine ⟨Finset.mem_insert_self _ _, fun h1 ↦ ?_⟩
  rcases Finset.mem_insert.mp h1 with h01 | himg
  · exact (zero_ne_one_fin_add_two n) h01.symm
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp himg; exact diamondMidVertex_ne_one n k hk

private lemma diamondGraph_cutEdges_eq_of_isAdmissible (n : ℕ)
    {T : Finset (Fin (n + 2))} (hT : IsAdmissibleCut (0 : Fin (n + 2)) 1 T) :
    cutEdges (diamondGraph n) T =
      (Finset.univ.filter (fun k : Fin n ↦ diamondMidVertex n k ∉ T)).image (diamondSrcEdge n) ∪
      (Finset.univ.filter (fun k : Fin n ↦ diamondMidVertex n k ∈ T)).image
        (diamondDstEdge n) := by
  have h0T : (0 : Fin (n + 2)) ∈ T := (isAdmissibleCut_iff _ _ _).mp hT |>.1
  have h1T : (1 : Fin (n + 2)) ∉ T := (isAdmissibleCut_iff _ _ _).mp hT |>.2
  ext e; rw [mem_cutEdges_iff, SimpleGraph.mem_edgeFinset, mem_diamondGraph_edgeSet_iff,
    Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, rfl⟩ | ⟨k, rfl⟩, hcr⟩
    · refine Or.inl ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
      rw [diamondSrcEdge, Sym2.crosses_mk_iff] at hcr
      rcases hcr with ⟨_, hmk⟩ | ⟨_, h0n⟩
      · exact hmk
      · exact False.elim (h0n h0T)
    · refine Or.inr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
      rw [diamondDstEdge, Sym2.crosses_mk_iff] at hcr
      rcases hcr with ⟨hmk, _⟩ | ⟨h1, _⟩
      · exact hmk
      · exact False.elim (h1T h1)
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨Or.inl ⟨k, rfl⟩, Sym2.crosses_mk_iff.mpr (Or.inl ⟨h0T, (Finset.mem_filter.mp hk).2⟩)⟩
    · exact ⟨Or.inr ⟨k, rfl⟩, Sym2.crosses_mk_iff.mpr (Or.inl ⟨(Finset.mem_filter.mp hk).2, h1T⟩)⟩

private lemma diamondGraph_sum_cutEdges_eq (n : ℕ) (w : Sym2 (Fin (n + 2)) → ℝ)
    {T : Finset (Fin (n + 2))} (hT : IsAdmissibleCut (0 : Fin (n + 2)) 1 T) :
    ∑ e ∈ cutEdges (diamondGraph n) T, w e =
      ∑ k : Fin n,
        if diamondMidVertex n k ∈ T then w (diamondDstEdge n k) else w (diamondSrcEdge n k) := by
  classical
  let Aoff := Finset.univ.filter (fun k : Fin n ↦ diamondMidVertex n k ∉ T)
  let Aon := Finset.univ.filter (fun k : Fin n ↦ diamondMidVertex n k ∈ T)
  have hdisj : Disjoint (Aoff.image (diamondSrcEdge n)) (Aon.image (diamondDstEdge n)) :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he2
      exact diamondSrcEdge_ne_diamondDstEdge n k j hj.symm
  rw [diamondGraph_cutEdges_eq_of_isAdmissible n hT, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ diamondSrcEdge_injective n h),
    Finset.sum_image (fun a _ b _ h ↦ diamondDstEdge_injective n h)]
  let f : Fin n → ℝ := fun k ↦
    if diamondMidVertex n k ∈ T then w (diamondDstEdge n k) else w (diamondSrcEdge n k)
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun k ↦ diamondMidVertex n k ∈ T) f).symm
  have h1 : ∑ k ∈ Aon, f k = ∑ k ∈ Aon, w (diamondDstEdge n k) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [f, (Finset.mem_filter.mp hk).2]
  have h2 : ∑ k ∈ Aoff, f k = ∑ k ∈ Aoff, w (diamondSrcEdge n k) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [f, (Finset.mem_filter.mp hk).2]
  rw [hpart, add_comm, h1, h2]

theorem diamondMinCutSide_isMinCut (n : ℕ) {rMin rMax : ℝ} (h : rMin ≤ rMax)
    (A : Finset (Fin n)) :
    IsMinCut (diamondGraph n) 0 1 (diamondRealization n rMin rMax A)
      (diamondMinCutSide n A) := by
  rw [isMinCut_iff_sum]
  refine ⟨diamondMinCutSide_isAdmissibleCut n A, fun T hT ↦ ?_⟩
  rw [diamondGraph_sum_cutEdges_eq n _ (diamondMinCutSide_isAdmissibleCut n A),
    diamondGraph_sum_cutEdges_eq n _ hT]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hkA : k ∈ A <;> by_cases hkT : diamondMidVertex n k ∈ T <;>
    simp [mem_diamondMinCutSide_mid_iff, hkA, hkT] <;> linarith

theorem diamondMinCutSide_unique_isMinCut (n : ℕ) {rMin rMax : ℝ} (h : rMin < rMax)
    (A : Finset (Fin n)) {T : Finset (Fin (n + 2))}
    (hT : IsMinCut (diamondGraph n) 0 1 (diamondRealization n rMin rMax A) T) :
    T = diamondMinCutSide n A := by
  rw [isMinCut_iff_sum] at hT
  have hTadm : IsAdmissibleCut (0 : Fin (n + 2)) 1 T := hT.1
  have hle := hT.2 _ (diamondMinCutSide_isAdmissibleCut n A)
  rw [diamondGraph_sum_cutEdges_eq n _ hTadm,
    diamondGraph_sum_cutEdges_eq n _ (diamondMinCutSide_isAdmissibleCut n A)] at hle
  let f : Finset (Fin (n + 2)) → Fin n → ℝ := fun S k ↦
    if diamondMidVertex n k ∈ S then diamondRealization n rMin rMax A (diamondDstEdge n k)
    else diamondRealization n rMin rMax A (diamondSrcEdge n k)
  have hpt : ∀ k : Fin n, f (diamondMinCutSide n A) k ≤ f T k := fun k ↦ by
    by_cases hkA : k ∈ A <;> by_cases hkT : diamondMidVertex n k ∈ T <;>
      simp [f, mem_diamondMinCutSide_mid_iff, hkA, hkT] <;> linarith
  have heq : ∀ k ∈ (Finset.univ : Finset (Fin n)), f T k = f (diamondMinCutSide n A) k := by
    have hdiff := (Finset.sum_eq_zero_iff_of_nonneg fun k (_ : k ∈ Finset.univ) ↦
      sub_nonneg.mpr (hpt k)).mp (le_antisymm
        (by rw [Finset.sum_sub_distrib]; exact sub_nonpos.mpr hle)
        (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hpt k)))
    exact fun k hk ↦ sub_eq_zero.mp (hdiff k hk)
  ext v
  have h0T : (0 : Fin (n + 2)) ∈ T := (isAdmissibleCut_iff _ _ _).mp hTadm |>.1
  have h1T : (1 : Fin (n + 2)) ∉ T := (isAdmissibleCut_iff _ _ _).mp hTadm |>.2
  have h0S : (0 : Fin (n + 2)) ∈ diamondMinCutSide n A :=
    (isAdmissibleCut_iff _ _ _).mp (diamondMinCutSide_isAdmissibleCut n A) |>.1
  have h1S : (1 : Fin (n + 2)) ∉ diamondMinCutSide n A :=
    (isAdmissibleCut_iff _ _ _).mp (diamondMinCutSide_isAdmissibleCut n A) |>.2
  by_cases hv0 : v = 0
  · simp [hv0, h0T, h0S]
  · by_cases hv1 : v = 1
    · simp [hv1, h1T, h1S]
    · have hv0' : v.val ≠ 0 := fun h0 ↦ hv0 (Fin.ext h0)
      have hv1' : v.val ≠ 1 := fun h1 ↦ hv1 (Fin.ext (by rw [fin_one_val_add_two]; exact h1))
      let k : Fin n := ⟨v.val - 2, by omega⟩
      have hvk : diamondMidVertex n k = v := Fin.ext (by change (v.val - 2) + 2 = v.val; omega)
      rw [← hvk]
      have hkeq := heq k (Finset.mem_univ k)
      by_cases hkA : k ∈ A <;> by_cases hkT : diamondMidVertex n k ∈ T <;>
        simp [f, mem_diamondMinCutSide_mid_iff, hkA, hkT] at hkeq ⊢ <;> linarith

theorem mem_cutEdges_diamondMinCutSide_dst_iff (n : ℕ) (A : Finset (Fin n)) (k : Fin n) :
    diamondDstEdge n k ∈ cutEdges (diamondGraph n) (diamondMinCutSide n A) ↔ k ∈ A := by
  have h1S : (1 : Fin (n + 2)) ∉ diamondMinCutSide n A :=
    (isAdmissibleCut_iff _ _ _).mp (diamondMinCutSide_isAdmissibleCut n A) |>.2
  have hedge : diamondDstEdge n k ∈ (diamondGraph n).edgeSet :=
    (mem_diamondGraph_edgeSet_iff n _).mpr (Or.inr ⟨k, rfl⟩)
  rw [mem_cutEdges_iff, SimpleGraph.mem_edgeFinset, diamondDstEdge, Sym2.crosses_mk_iff]
  constructor
  · rintro ⟨_, ⟨hmk, _⟩ | ⟨h1, _⟩⟩
    · exact (mem_diamondMinCutSide_mid_iff n A k).mp hmk
    · exact False.elim (h1S h1)
  · intro hk; exact ⟨hedge, Or.inl ⟨(mem_diamondMinCutSide_mid_iff n A k).mpr hk, h1S⟩⟩

theorem cutEdges_diamondMinCutSide_injective (n : ℕ) :
    Function.Injective (fun A : Finset (Fin n) ↦
      cutEdges (diamondGraph n) (diamondMinCutSide n A)) := fun A B h ↦ by
  ext k
  rw [← mem_cutEdges_diamondMinCutSide_dst_iff n A k,
    ← mem_cutEdges_diamondMinCutSide_dst_iff n B k]
  exact iff_of_eq (congr_arg (diamondDstEdge n k ∈ ·) h)

/-- **Exponential number of distinct minimum cuts (Section V-A, Fig. 1)**: `diamondGraph n`
has `n + 2` vertices and `2 * n` edges, and admits `2 ^ n` distinct minimum-cut edge sets
realized across valid uniform-interval rate assignments `[rMin, rMax]` with `rMin < rMax`. -/
theorem exponential_distinct_minCuts (n : ℕ) {rMin rMax : ℝ} (h : rMin < rMax) :
    (Finset.univ.image (fun A : Finset (Fin n) ↦
      cutEdges (diamondGraph n) (diamondMinCutSide n A))).card = 2 ^ n ∧
    (∀ A : Finset (Fin n),
      IsValidRealization (diamondGraph n) (fun _ ↦ rMin) (fun _ ↦ rMax)
        (diamondRealization n rMin rMax A) ∧
      IsMinCut (diamondGraph n) 0 1 (diamondRealization n rMin rMax A)
        (diamondMinCutSide n A)) ∧
    Nat.card {C : Finset (Sym2 (Fin (n + 2))) //
      ∃ r S, IsValidRealization (diamondGraph n) (fun _ ↦ rMin) (fun _ ↦ rMax) r ∧
        IsMinCut (diamondGraph n) 0 1 r S ∧ cutEdges (diamondGraph n) S = C} = 2 ^ n := by
  refine ⟨?_, fun A ↦ ⟨diamondRealization_isValidRealization n h.le A,
    diamondMinCutSide_isMinCut n h.le A⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ (cutEdges_diamondMinCutSide_injective n),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  · let CutSet := {C : Finset (Sym2 (Fin (n + 2))) //
      ∃ r S, IsValidRealization (diamondGraph n) (fun _ ↦ rMin) (fun _ ↦ rMax) r ∧
        IsMinCut (diamondGraph n) 0 1 r S ∧ cutEdges (diamondGraph n) S = C}
    apply le_antisymm
    · let f : CutSet → {S : Finset (Fin (n + 2)) // IsAdmissibleCut (0 : Fin (n + 2)) 1 S} :=
        fun C ↦ ⟨Classical.choose C.2.choose_spec,
          (isMinCut_iff _ _ _ _ _).mp (Classical.choose_spec C.2.choose_spec).2.1 |>.1⟩
      have hf_inj : Function.Injective f := fun C₁ C₂ hC ↦ Subtype.ext <| by
        rw [← (Classical.choose_spec C₁.2.choose_spec).2.2,
          ← (Classical.choose_spec C₂.2.choose_spec).2.2]
        exact congr_arg (cutEdges (diamondGraph n)) (congr_arg Subtype.val hC)
      have hcadm := card_admissibleCuts (zero_ne_one_fin_add_two n)
      rw [Fintype.card_fin, show n + 2 - 2 = n by omega] at hcadm
      exact (Nat.card_le_card_of_injective f hf_inj).trans hcadm.le
    · let g : Finset (Fin n) → CutSet := fun A ↦
        ⟨cutEdges (diamondGraph n) (diamondMinCutSide n A),
          diamondRealization n rMin rMax A, diamondMinCutSide n A,
          diamondRealization_isValidRealization n h.le A,
          diamondMinCutSide_isMinCut n h.le A, rfl⟩
      have hcard := Nat.card_le_card_of_injective g fun A B hAB ↦
        cutEdges_diamondMinCutSide_injective n (congr_arg Subtype.val hAB)
      rwa [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin] at hcard

end ExponentialMinCuts

section StabilityDefinitions

variable {V : Type*}

/-- **Minimum-cut stability (Definition `\ref{def:stability}`)**: the edge set `C₀` is realized by
some minimum $s$–$d$ cut under every valid edge-rate realization `r ∈ [lo, hi]`. -/
def IsMinCutStable [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (s d : V)
    (lo hi : Sym2 V → ℝ) (C₀ : Finset (Sym2 V)) : Prop :=
  ∀ r, IsValidRealization G lo hi r → ∃ S, IsMinCut G s d r S ∧ cutEdges G S = C₀

theorem isMinCutStable_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (s d : V)
    (lo hi : Sym2 V → ℝ) (C₀ : Finset (Sym2 V)) :
    IsMinCutStable G s d lo hi C₀ ↔
      ∀ r, IsValidRealization G lo hi r → ∃ S, IsMinCut G s d r S ∧ cutEdges G S = C₀ := by rfl

/-- **Strict minimum-cut stability**: `C₀` is stable and every minimum $s$–$d$ cut under any
valid realization `r ∈ [lo, hi]` has cut-edge set equal to `C₀`. -/
def IsStrictlyMinCutStable [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (s d : V)
    (lo hi : Sym2 V → ℝ) (C₀ : Finset (Sym2 V)) : Prop :=
  IsMinCutStable G s d lo hi C₀ ∧
    ∀ r S, IsValidRealization G lo hi r → IsMinCut G s d r S → cutEdges G S = C₀

theorem isStrictlyMinCutStable_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (s d : V) (lo hi : Sym2 V → ℝ) (C₀ : Finset (Sym2 V)) :
    IsStrictlyMinCutStable G s d lo hi C₀ ↔
      IsMinCutStable G s d lo hi C₀ ∧
        ∀ r S, IsValidRealization G lo hi r → IsMinCut G s d r S → cutEdges G S = C₀ := by rfl

theorem IsStrictlyMinCutStable.isMinCutStable [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {s d : V} {lo hi : Sym2 V → ℝ} {C₀ : Finset (Sym2 V)}
    (h : IsStrictlyMinCutStable G s d lo hi C₀) : IsMinCutStable G s d lo hi C₀ := h.1

/-- Equivalence between strict stability of a fixed cut-edge set `C₀` and the pairwise
cut-edge equivalence formulation `∀ r₁ r₂, MC(r₁) ~ MC(r₂)`. -/
theorem isStrictlyMinCutStable_iff_pairwise_equivalent [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {s d : V} (hsd : s ≠ d) {lo hi : Sym2 V → ℝ}
    (hle : ∀ e ∈ G.edgeSet, lo e ≤ hi e) :
    (∃ C₀, IsStrictlyMinCutStable G s d lo hi C₀) ↔
      ∀ r₁ r₂ S₁ S₂, IsValidRealization G lo hi r₁ → IsValidRealization G lo hi r₂ →
        IsMinCut G s d r₁ S₁ → IsMinCut G s d r₂ S₂ → AreCutEdgesEquivalent G S₁ S₂ := by
  constructor
  · rintro ⟨C₀, _, hstrict⟩ r₁ r₂ S₁ S₂ hr₁ hr₂ hS₁ hS₂
    rw [areCutEdgesEquivalent_def, hstrict r₁ S₁ hr₁ hS₁, hstrict r₂ S₂ hr₂ hS₂]
  · intro hpairs
    let r₀ := edgeSupported G lo
    have hr₀ : IsValidRealization G lo hi r₀ :=
      isValidRealization_edgeSupported fun e he ↦ ⟨le_rfl, hle e he⟩
    obtain ⟨S₀, hS₀⟩ := exists_isMinCut G hsd r₀
    refine ⟨cutEdges G S₀, ⟨fun r hr ↦ ?_, fun r S hr hS ↦ ?_⟩⟩
    · obtain ⟨S, hS⟩ := exists_isMinCut G hsd r
      exact ⟨S, hS, hpairs r r₀ S S₀ hr hr₀ hS hS₀⟩
    · exact hpairs r r₀ S S₀ hr hr₀ hS hS₀

end StabilityDefinitions

section StableThroughputBounds

variable {V : Type*}

/-- Stable upper throughput formula (`\ref{etaMaxStable}`, L298):
`∑_{e ∈ C₀} r(t⁻)/α_e + √(∑_{e ∈ C₀} var_e) / ∑_{e ∈ C₀} RTT_e`. -/
noncomputable def etaMaxStable (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C₀ : Finset (Sym2 V)) : ℝ :=
  (∑ e ∈ C₀, normMeanRate G rPrev rtt e) + Real.sqrt (∑ e ∈ C₀, var e) / (∑ e ∈ C₀, (rtt e : ℝ))

theorem etaMaxStable_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C₀ : Finset (Sym2 V)) :
    etaMaxStable G rPrev var rtt C₀ = (∑ e ∈ C₀, normMeanRate G rPrev rtt e) +
      Real.sqrt (∑ e ∈ C₀, var e) / (∑ e ∈ C₀, (rtt e : ℝ)) := by rfl

/-- Stable lower throughput formula (`\ref{etaMimStable}`, L299):
`∑_{e ∈ C₀} r(t⁻)/α_e - √(∑_{e ∈ C₀} var_e) / ∑_{e ∈ C₀} RTT_e`. -/
noncomputable def etaMinStable (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C₀ : Finset (Sym2 V)) : ℝ :=
  (∑ e ∈ C₀, normMeanRate G rPrev rtt e) - Real.sqrt (∑ e ∈ C₀, var e) / (∑ e ∈ C₀, (rtt e : ℝ))

theorem etaMinStable_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C₀ : Finset (Sym2 V)) :
    etaMinStable G rPrev var rtt C₀ = (∑ e ∈ C₀, normMeanRate G rPrev rtt e) -
      Real.sqrt (∑ e ∈ C₀, var e) / (∑ e ∈ C₀, (rtt e : ℝ)) := by rfl

theorem etaMinStable_le_etaMaxStable (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C₀ : Finset (Sym2 V)) :
    etaMinStable G rPrev var rtt C₀ ≤ etaMaxStable G rPrev var rtt C₀ := by
  rw [etaMinStable_def, etaMaxStable_def]
  have : 0 ≤ Real.sqrt (∑ e ∈ C₀, var e) / (∑ e ∈ C₀, (rtt e : ℝ)) := by positivity
  linarith

private lemma sqrt_sum_le_sum_sqrt {α : Type*} (s : Finset α) (f : α → ℝ) :
    Real.sqrt (∑ a ∈ s, f a) ≤ ∑ a ∈ s, Real.sqrt (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.sqrt_add_le_add_sqrt _ _).trans (add_le_add le_rfl ih)

private lemma cutDev_le_sum_linkDev (var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ)
    {C₀ : Finset (Sym2 V)} (hrtt : ∀ e ∈ C₀, 0 < rtt e) :
    Real.sqrt (∑ e ∈ C₀, var e) / (∑ e ∈ C₀, (rtt e : ℝ)) ≤
      ∑ e ∈ C₀, Real.sqrt (var e) / (rtt e : ℝ) := by
  by_cases hne : C₀.Nonempty
  · have hrtt_sum_pos : 0 < ∑ e ∈ C₀, (rtt e : ℝ) :=
      Finset.sum_pos (fun e he ↦ Nat.cast_pos.mpr (hrtt e he)) hne
    calc Real.sqrt (∑ e ∈ C₀, var e) / (∑ e ∈ C₀, (rtt e : ℝ))
        ≤ (∑ e ∈ C₀, Real.sqrt (var e)) / (∑ e ∈ C₀, (rtt e : ℝ)) :=
          div_le_div_of_nonneg_right (sqrt_sum_le_sum_sqrt C₀ var) hrtt_sum_pos.le
      _ = ∑ e ∈ C₀, Real.sqrt (var e) / (∑ e' ∈ C₀, (rtt e' : ℝ)) := Finset.sum_div _ _ _
      _ ≤ ∑ e ∈ C₀, Real.sqrt (var e) / (rtt e : ℝ) := Finset.sum_le_sum fun e he ↦
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Nat.cast_pos.mpr (hrtt e he))
            (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) he)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Box-vs-cut nesting: `∑_{e ∈ C₀} normMinRate ... 1 e ≤ etaMinStable ... C₀`. -/
theorem sum_normMinRate_le_etaMinStable (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {C₀ : Finset (Sym2 V)}
    (hrtt : ∀ e ∈ C₀, 0 < rtt e) :
    ∑ e ∈ C₀, normMinRate G rPrev var rtt 1 e ≤ etaMinStable G rPrev var rtt C₀ := by
  have hdev := cutDev_le_sum_linkDev var rtt hrtt
  rw [etaMinStable_def]; simp_rw [normMinRate_def, one_mul, Finset.sum_sub_distrib]; linarith

/-- Cut-vs-box nesting: `etaMaxStable ... C₀ ≤ ∑_{e ∈ C₀} normMaxRate ... 1 e`. -/
theorem etaMaxStable_le_sum_normMaxRate (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {C₀ : Finset (Sym2 V)}
    (hrtt : ∀ e ∈ C₀, 0 < rtt e) :
    etaMaxStable G rPrev var rtt C₀ ≤ ∑ e ∈ C₀, normMaxRate G rPrev var rtt 1 e := by
  have hdev := cutDev_le_sum_linkDev var rtt hrtt
  rw [etaMaxStable_def]; simp_rw [normMaxRate_def, one_mul, Finset.sum_add_distrib]; linarith

/-- **Stable throughput bounds (Section V-B, `\ref{etaMaxStable}`–`\ref{etaMimStable}`)**:
when `C₀ = cutEdges G S₀` is stable (`IsMinCutStable G s d lo hi C₀`) and `r` is a valid
realization whose aggregate deviation on `C₀` is within `√(∑_{e ∈ C₀} var e) / ∑_{e ∈ C₀} RTT_e`,
both `pairCutCapacity r S₀` and the network minimum-cut capacity `pairMinimumValue` lie in
`[etaMinStable, etaMaxStable]`. -/
theorem etaMinStable_le_realized_cut_le_etaMaxStable [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {s d : V} (hsd : s ≠ d) {lo hi : Sym2 V → ℝ}
    {rPrev var : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {S₀ : Finset V}
    (hS₀ : IsAdmissibleCut s d S₀) (hstab : IsMinCutStable G s d lo hi (cutEdges G S₀))
    {r : Sym2 V → ℝ} (hr : IsValidRealization G lo hi r)
    (hagg : |∑ e ∈ cutEdges G S₀, r e - ∑ e ∈ cutEdges G S₀, normMeanRate G rPrev rtt e| ≤
      Real.sqrt (∑ e ∈ cutEdges G S₀, var e) / (∑ e ∈ cutEdges G S₀, (rtt e : ℝ))) :
    (etaMinStable G rPrev var rtt (cutEdges G S₀) ≤ TauCeti.pairCutCapacity r S₀ ∧
      TauCeti.pairCutCapacity r S₀ ≤ etaMaxStable G rPrev var rtt (cutEdges G S₀)) ∧
    (etaMinStable G rPrev var rtt (cutEdges G S₀) ≤
        TauCeti.TerminalCut.pairMinimumValue (TauCeti.pairCutCapacity (edgeSupported G r)) s d ∧
      TauCeti.TerminalCut.pairMinimumValue (TauCeti.pairCutCapacity (edgeSupported G r)) s d ≤
        etaMaxStable G rPrev var rtt (cutEdges G S₀)) := by
  have hbounds := abs_le.mp hagg
  have hlo_cut : etaMinStable G rPrev var rtt (cutEdges G S₀) ≤ ∑ e ∈ cutEdges G S₀, r e := by
    rw [etaMinStable_def]; linarith [hbounds.1]
  have hhi_cut : ∑ e ∈ cutEdges G S₀, r e ≤ etaMaxStable G rPrev var rtt (cutEdges G S₀) := by
    rw [etaMaxStable_def]; linarith [hbounds.2]
  have hcap : TauCeti.pairCutCapacity r S₀ = ∑ e ∈ cutEdges G S₀, r e :=
    pairCutCapacity_eq_sum_cutEdges G ((isValidRealization_iff G lo hi r).mp hr).1 S₀
  obtain ⟨S, hSmin, hSeq⟩ := hstab r hr
  have hmin_eq :
      TauCeti.TerminalCut.pairMinimumValue (TauCeti.pairCutCapacity (edgeSupported G r)) s d =
        ∑ e ∈ cutEdges G S₀, r e := by
    rw [← ((isMinCut_iff_pairMinimumValue G s d r S).mp hSmin).2,
      pairCutCapacity_edgeSupported_eq_sum, hSeq]
  let _ := hS₀; let _ := hsd
  refine ⟨⟨hcap ▸ hlo_cut, hcap ▸ hhi_cut⟩, ?_⟩
  rw [hmin_eq]; exact ⟨hlo_cut, hhi_cut⟩

/-- Specialization of `etaMinStable_le_realized_cut_le_etaMaxStable` to a single bottleneck link
`|C₀| = 1`, where link-wise bounds `[normMinRate 1, normMaxRate 1]` coincide with
`[etaMinStable, etaMaxStable]`. -/
theorem etaMinStable_le_realized_cut_le_etaMaxStable_of_card_eq_one [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {s d : V} (hsd : s ≠ d)
    {lo hi rPrev var : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {S₀ : Finset V}
    (hS₀ : IsAdmissibleCut s d S₀) (hcard : (cutEdges G S₀).card = 1)
    (hstab : IsMinCutStable G s d lo hi (cutEdges G S₀))
    {r : Sym2 V → ℝ} (hr : IsValidRealization G lo hi r)
    (hlink : ∀ e ∈ cutEdges G S₀,
      normMinRate G rPrev var rtt 1 e ≤ r e ∧ r e ≤ normMaxRate G rPrev var rtt 1 e) :
    (etaMinStable G rPrev var rtt (cutEdges G S₀) ≤ TauCeti.pairCutCapacity r S₀ ∧
      TauCeti.pairCutCapacity r S₀ ≤ etaMaxStable G rPrev var rtt (cutEdges G S₀)) ∧
    (etaMinStable G rPrev var rtt (cutEdges G S₀) ≤
        TauCeti.TerminalCut.pairMinimumValue (TauCeti.pairCutCapacity (edgeSupported G r)) s d ∧
      TauCeti.TerminalCut.pairMinimumValue (TauCeti.pairCutCapacity (edgeSupported G r)) s d ≤
        etaMaxStable G rPrev var rtt (cutEdges G S₀)) := by
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨hle1, hle2⟩ := hlink e₀ (he₀ ▸ Finset.mem_singleton_self e₀)
  rw [normMinRate_def, one_mul] at hle1; rw [normMaxRate_def, one_mul] at hle2
  have hagg :
      |∑ e ∈ cutEdges G S₀, r e - ∑ e ∈ cutEdges G S₀, normMeanRate G rPrev rtt e| ≤
        Real.sqrt (∑ e ∈ cutEdges G S₀, var e) / (∑ e ∈ cutEdges G S₀, (rtt e : ℝ)) := by
    simp only [he₀, Finset.sum_singleton]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact etaMinStable_le_realized_cut_le_etaMaxStable G hsd hS₀ hstab hr hagg

/-- Box-interval stability bound: for every realization in `[normMinRate 1, normMaxRate 1]`,
when `C₀ = cutEdges G S₀` is stable, the minimum-cut capacity lies in
`[∑ normMinRate 1, ∑ normMaxRate 1]`. -/
theorem sum_normMinRate_le_realized_minCut_le_sum_normMaxRate [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {s d : V} {lo hi rPrev var : Sym2 V → ℝ} {rtt : Sym2 V → ℕ}
    {S₀ : Finset V} (hstab : IsMinCutStable G s d lo hi (cutEdges G S₀))
    {r : Sym2 V → ℝ} (hr : IsValidRealization G lo hi r)
    (hlink : ∀ e ∈ cutEdges G S₀,
      normMinRate G rPrev var rtt 1 e ≤ r e ∧ r e ≤ normMaxRate G rPrev var rtt 1 e) :
    ∑ e ∈ cutEdges G S₀, normMinRate G rPrev var rtt 1 e ≤
      TauCeti.TerminalCut.pairMinimumValue (TauCeti.pairCutCapacity (edgeSupported G r)) s d ∧
    TauCeti.TerminalCut.pairMinimumValue (TauCeti.pairCutCapacity (edgeSupported G r)) s d ≤
      ∑ e ∈ cutEdges G S₀, normMaxRate G rPrev var rtt 1 e := by
  obtain ⟨S, hSmin, hSeq⟩ := hstab r hr
  rw [← ((isMinCut_iff_pairMinimumValue G s d r S).mp hSmin).2,
    pairCutCapacity_edgeSupported_eq_sum, hSeq]
  exact ⟨Finset.sum_le_sum fun e he ↦ (hlink e he).1,
    Finset.sum_le_sum fun e he ↦ (hlink e he).2⟩

/-- **Max-flow / stable-interval corollary**: under `0 ≤ r` on `G.edgeSet` and aggregate
deviation within `√(∑ var) / ∑ RTT`, there exists an $s$–$d$ flow in `G` whose value lies in
`[etaMinStable, etaMaxStable]`. -/
theorem exists_flow_in_stable_interval [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {s d : V} (hsd : s ≠ d) {lo hi rPrev var : Sym2 V → ℝ}
    {rtt : Sym2 V → ℕ} {S₀ : Finset V} (hS₀ : IsAdmissibleCut s d S₀)
    (hstab : IsMinCutStable G s d lo hi (cutEdges G S₀))
    {r : Sym2 V → ℝ} (hr : IsValidRealization G lo hi r)
    (hr_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ r e)
    (hagg : |∑ e ∈ cutEdges G S₀, r e - ∑ e ∈ cutEdges G S₀, normMeanRate G rPrev rtt e| ≤
      Real.sqrt (∑ e ∈ cutEdges G S₀, var e) / (∑ e ∈ cutEdges G S₀, (rtt e : ℝ))) :
    ∃ f : TauCeti.Flow
      ((Graph.ofSimpleGraph G).bidirectedCapacity
        (G.ofSimpleGraphCapacity (edgeSupported G r)))
      (G.toOfSimpleGraphVertex s) (G.toOfSimpleGraphVertex d),
      etaMinStable G rPrev var rtt (cutEdges G S₀) ≤ f.val ∧
        f.val ≤ etaMaxStable G rPrev var rtt (cutEdges G S₀) := by
  have hsupp : ∀ p : Sym2 V, ¬p.IsDiag → p ∉ G.edgeSet → edgeSupported G r p = 0 :=
    fun p _ hp ↦ edgeSupported_apply_of_not_mem r hp
  have hc : ∀ p ∈ G.edgeSet, 0 ≤ edgeSupported G r p := fun p hp ↦ by
    rw [edgeSupported_apply_of_mem r hp]; exact hr_nonneg p hp
  obtain ⟨S, hSmin, _⟩ := hstab r hr
  obtain ⟨f, ⟨_, S', hsS', hdS', hfval'⟩⟩ := SimpleGraph.exists_flow_val_eq_pairCutCapacity
    (G := G) (edgeSupported G r) hsd hc hsupp
  have hSadm := ((isMinCut_iff G s d r S).mp hSmin).1
  have hmin := ((isMinCut_iff_pairMinimumValue G s d r S).mp hSmin).2
  have hbounds := (etaMinStable_le_realized_cut_le_etaMaxStable G hsd hS₀ hstab hr hagg).2
  have hf_eq : f.val =
      TauCeti.TerminalCut.pairMinimumValue
        (TauCeti.pairCutCapacity (edgeSupported G r)) s d := by
    refine le_antisymm ?_ (hfval' ▸ TauCeti.TerminalCut.pairMinimumValue_le _ hsS' hdS')
    rw [← hmin]; exact f.val_le_pairCutCapacity hsupp
      ((isAdmissibleCut_iff s d S).mp hSadm).1 ((isAdmissibleCut_iff s d S).mp hSadm).2
  exact ⟨f, hf_eq ▸ hbounds.1, hf_eq ▸ hbounds.2⟩

/-- For any admissible $s$–$d$ cut `S₀`, the minimum over cuts of `etaMaxStable` is at most
`etaMaxStable ... (cutEdges G S₀)`. -/
theorem etaMax_le_etaMaxStable [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] {s d : V}
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {S₀ : Finset V}
    (hS₀ : IsAdmissibleCut s d S₀) :
    TauCeti.TerminalCut.pairMinimumValue
        (fun S ↦ etaMaxStable G rPrev var rtt (cutEdges G S)) s d ≤
      etaMaxStable G rPrev var rtt (cutEdges G S₀) :=
  TauCeti.TerminalCut.pairMinimumValue_le _
    ((isAdmissibleCut_iff s d S₀).mp hS₀).1 ((isAdmissibleCut_iff s d S₀).mp hS₀).2

/-- For any admissible $s$–$d$ cut `S₀`, the minimum over cuts of `etaMinStable` is at most
`etaMinStable ... (cutEdges G S₀)`. -/
theorem etaMin_le_etaMinStable [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] {s d : V}
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {S₀ : Finset V}
    (hS₀ : IsAdmissibleCut s d S₀) :
    TauCeti.TerminalCut.pairMinimumValue
        (fun S ↦ etaMinStable G rPrev var rtt (cutEdges G S)) s d ≤
      etaMinStable G rPrev var rtt (cutEdges G S₀) :=
  TauCeti.TerminalCut.pairMinimumValue_le _
    ((isAdmissibleCut_iff s d S₀).mp hS₀).1 ((isAdmissibleCut_iff s d S₀).mp hS₀).2

private lemma top_fin3_edgeFinset :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(2, 1)} := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> simp

private lemma top_fin3_maxRtt_eq {rtt : Sym2 (Fin 3) → ℕ} {M : ℕ}
    (hbound : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, rtt e ≤ M)
    {e₀ : Sym2 (Fin 3)} (he₀ : e₀ ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset) (heq : rtt e₀ = M) :
    maxRtt (⊤ : SimpleGraph (Fin 3)) rtt = M := by
  apply le_antisymm
  · obtain ⟨e, he, hmax⟩ := exists_mem_maxRtt_eq (⊤ : SimpleGraph (Fin 3)) ⟨e₀, he₀⟩ rtt
    rw [← hmax]; exact hbound e he
  · rw [← heq]; exact le_maxRtt_of_mem (⊤ : SimpleGraph (Fin 3)) he₀

private lemma top_fin3_cutEdges_zero :
    cutEdges (⊤ : SimpleGraph (Fin 3)) {0} = {s(0, 1), s(0, 2)} := by
  ext e; rw [mem_cutEdges_iff, top_fin3_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

private lemma top_fin3_cutEdges_zero_two :
    cutEdges (⊤ : SimpleGraph (Fin 3)) {0, 2} = {s(0, 1), s(2, 1)} := by
  ext e; rw [mem_cutEdges_iff, top_fin3_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

private lemma top_fin3_etaMaxStable_zero (rPrev var : Sym2 (Fin 3) → ℝ) (rtt : Sym2 (Fin 3) → ℕ) :
    etaMaxStable (⊤ : SimpleGraph (Fin 3)) rPrev var rtt
      (cutEdges (⊤ : SimpleGraph (Fin 3)) {0}) =
    (normMeanRate (⊤ : SimpleGraph (Fin 3)) rPrev rtt s(0, 1) +
      normMeanRate (⊤ : SimpleGraph (Fin 3)) rPrev rtt s(0, 2)) +
    Real.sqrt (var s(0, 1) + var s(0, 2)) / ((rtt s(0, 1) : ℝ) + (rtt s(0, 2) : ℝ)) := by
  simp only [etaMaxStable_def, top_fin3_cutEdges_zero,
    Finset.sum_pair (by simp : s((0 : Fin 3), 1) ≠ s(0, 2))]

private lemma top_fin3_etaMaxStable_zero_two (rPrev var : Sym2 (Fin 3) → ℝ)
    (rtt : Sym2 (Fin 3) → ℕ) :
    etaMaxStable (⊤ : SimpleGraph (Fin 3)) rPrev var rtt
      (cutEdges (⊤ : SimpleGraph (Fin 3)) {0, 2}) =
    (normMeanRate (⊤ : SimpleGraph (Fin 3)) rPrev rtt s(0, 1) +
      normMeanRate (⊤ : SimpleGraph (Fin 3)) rPrev rtt s(2, 1)) +
    Real.sqrt (var s(0, 1) + var s(2, 1)) / ((rtt s(0, 1) : ℝ) + (rtt s(2, 1) : ℝ)) := by
  simp only [etaMaxStable_def, top_fin3_cutEdges_zero_two,
    Finset.sum_pair (by simp : s((0 : Fin 3), 1) ≠ s(2, 1))]

private lemma top_fin3_etaMinStable_zero (rPrev var : Sym2 (Fin 3) → ℝ) (rtt : Sym2 (Fin 3) → ℕ) :
    etaMinStable (⊤ : SimpleGraph (Fin 3)) rPrev var rtt
      (cutEdges (⊤ : SimpleGraph (Fin 3)) {0}) =
    (normMeanRate (⊤ : SimpleGraph (Fin 3)) rPrev rtt s(0, 1) +
      normMeanRate (⊤ : SimpleGraph (Fin 3)) rPrev rtt s(0, 2)) -
    Real.sqrt (var s(0, 1) + var s(0, 2)) / ((rtt s(0, 1) : ℝ) + (rtt s(0, 2) : ℝ)) := by
  simp only [etaMinStable_def, top_fin3_cutEdges_zero,
    Finset.sum_pair (by simp : s((0 : Fin 3), 1) ≠ s(0, 2))]

private lemma top_fin3_etaMinStable_zero_two (rPrev var : Sym2 (Fin 3) → ℝ)
    (rtt : Sym2 (Fin 3) → ℕ) :
    etaMinStable (⊤ : SimpleGraph (Fin 3)) rPrev var rtt
      (cutEdges (⊤ : SimpleGraph (Fin 3)) {0, 2}) =
    (normMeanRate (⊤ : SimpleGraph (Fin 3)) rPrev rtt s(0, 1) +
      normMeanRate (⊤ : SimpleGraph (Fin 3)) rPrev rtt s(2, 1)) -
    Real.sqrt (var s(0, 1) + var s(2, 1)) / ((rtt s(0, 1) : ℝ) + (rtt s(2, 1) : ℝ)) := by
  simp only [etaMinStable_def, top_fin3_cutEdges_zero_two,
    Finset.sum_pair (by simp : s((0 : Fin 3), 1) ≠ s(2, 1))]

private lemma top_fin3_admissible_cases {S : Finset (Fin 3)}
    (hS : IsAdmissibleCut (0 : Fin 3) 1 S) : S = {0} ∨ S = {0, 2} := by
  rw [isAdmissibleCut_iff] at hS
  by_cases h2 : (2 : Fin 3) ∈ S
  · right; ext x; fin_cases x <;> simp [hS.1, hS.2, h2]
  · left; ext x; fin_cases x <;> simp [hS.1, hS.2, h2]

private lemma top_fin3_strict_of_gap {p : Sym2 (Fin 3) → ℝ} {rtt : Sym2 (Fin 3) → ℕ}
    (hgap : normMaxRate (⊤ : SimpleGraph (Fin 3)) (linkMeanBase p) (linkVar p rtt) rtt 1
      s(0, 2) <
      normMinRate (⊤ : SimpleGraph (Fin 3)) (linkMeanBase p) (linkVar p rtt) rtt 1 s(2, 1)) :
    IsStrictlyMinCutStable (⊤ : SimpleGraph (Fin 3)) 0 1
      (normMinRate (⊤ : SimpleGraph (Fin 3)) (linkMeanBase p) (linkVar p rtt) rtt 1)
      (normMaxRate (⊤ : SimpleGraph (Fin 3)) (linkMeanBase p) (linkVar p rtt) rtt 1)
      (cutEdges (⊤ : SimpleGraph (Fin 3)) {0}) := by
  have h0adm : IsAdmissibleCut (0 : Fin 3) 1 {0} :=
    (isAdmissibleCut_iff _ _ _).mpr ⟨Finset.mem_singleton_self _, by simp⟩
  have hr_lt : ∀ r, IsValidRealization (⊤ : SimpleGraph (Fin 3))
      (normMinRate (⊤ : SimpleGraph (Fin 3)) (linkMeanBase p) (linkVar p rtt) rtt 1)
      (normMaxRate (⊤ : SimpleGraph (Fin 3)) (linkMeanBase p) (linkVar p rtt) rtt 1) r →
      ∑ e ∈ cutEdges (⊤ : SimpleGraph (Fin 3)) {0}, r e <
        ∑ e ∈ cutEdges (⊤ : SimpleGraph (Fin 3)) {0, 2}, r e := by
    intro r hr
    have hr' := (isValidRealization_iff _ _ _ _).mp hr
    have he02 : s(0, 2) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
      rw [← SimpleGraph.mem_edgeFinset, top_fin3_edgeFinset]; simp
    have he21 : s(2, 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
      rw [← SimpleGraph.mem_edgeFinset, top_fin3_edgeFinset]; simp
    rw [top_fin3_cutEdges_zero, top_fin3_cutEdges_zero_two,
      Finset.sum_pair (by simp : s((0 : Fin 3), 1) ≠ s(0, 2)),
      Finset.sum_pair (by simp : s((0 : Fin 3), 1) ≠ s(2, 1))]
    linarith [(hr'.2 s(0, 2) he02).2, (hr'.2 s(2, 1) he21).1]
  refine ⟨fun r hr ↦ ⟨{0}, ?_, rfl⟩, fun r S hr hS ↦ ?_⟩
  · rw [isMinCut_iff_sum]; refine ⟨h0adm, fun T hT ↦ ?_⟩
    rcases top_fin3_admissible_cases hT with rfl | rfl
    · exact le_rfl
    · exact (hr_lt r hr).le
  · rw [isMinCut_iff_sum] at hS
    rcases top_fin3_admissible_cases hS.1 with rfl | rfl
    · rfl
    · exact False.elim ((hr_lt r hr).not_ge (hS.2 {0} h0adm))

/-- **Counterexample (`etaMax < etaMaxStable` under strict stability)**: on
`⊤ : SimpleGraph (Fin 3)` with valid Bernoulli link parameters, `{0}` is strictly min-cut stable
yet `pairMinimumValue (fun S ↦ etaMaxStable ... (cutEdges G S)) 0 1 < etaMaxStable ...`. -/
theorem stable_etaMax_lt_etaMaxStable_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (_ : Fintype G.edgeSet) (p : Sym2 (Fin 3) → ℝ)
      (rtt : Sym2 (Fin 3) → ℕ),
      (∀ e ∈ G.edgeSet, 0 ≤ p e ∧ p e ≤ 1) ∧ (∀ e ∈ G.edgeSet, 0 < rtt e) ∧
      IsStrictlyMinCutStable G 0 1
        (normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1)
        (normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1) (cutEdges G {0}) ∧
      TauCeti.TerminalCut.pairMinimumValue
          (fun S ↦ etaMaxStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G S)) 0 1 <
        etaMaxStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let p : Sym2 (Fin 3) → ℝ := fun e ↦
    if e = s(0, 1) then 1 / 2 else if e = s(0, 2) then 1 else 99 / 100
  let rtt : Sym2 (Fin 3) → ℕ := fun e ↦ if e = s(2, 1) then 100 else 1
  have hmaxRtt : maxRtt G rtt = 100 :=
    top_fin3_maxRtt_eq (e₀ := s(2, 1)) (fun e _ ↦ by dsimp [rtt]; split_ifs <;> omega)
      (by rw [top_fin3_edgeFinset]; simp) (by simp [rtt])
  have hmean01 : normMeanRate G (linkMeanBase p) rtt s(0, 1) = 50 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]; norm_num
  have hmean02 : normMeanRate G (linkMeanBase p) rtt s(0, 2) = 0 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]
  have hmean21 : normMeanRate G (linkMeanBase p) rtt s(2, 1) = 1 / 100 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]; norm_num
  have hvar01 : linkVar p rtt s(0, 1) = 1 / 4 := by simp [linkVar_def, p, rtt]; norm_num
  have hvar02 : linkVar p rtt s(0, 2) = 0 := by simp [linkVar_def, p, rtt]
  have hvar21 : linkVar p rtt s(2, 1) = 99 / 100 := by simp [linkVar_def, p, rtt]; norm_num
  have hmax02 : normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(0, 2) = 0 := by
    simp [normMaxRate_def, hmean02, hvar02]
  have hmin21 : 0 < normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(2, 1) := by
    simp only [normMinRate_def, hmean21, hvar21, rtt, ↓reduceIte, Nat.cast_ofNat, one_mul]
    have hsq : Real.sqrt (99 / 100) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsqrt_half : Real.sqrt (1 / 4 + 0) = 1 / 2 := by
    rw [add_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have heta0 :
      etaMaxStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) = 50 + 1 / 4 := by
    rw [top_fin3_etaMaxStable_zero, hmean01, hmean02, hvar01, hvar02, hsqrt_half]
    simp only [rtt, show s((0 : Fin 3), 1) ≠ s(2, 1) by simp,
      show s((0 : Fin 3), 2) ≠ s(2, 1) by simp, ↓reduceIte, Nat.cast_one]
    norm_num
  have heta02 : etaMaxStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0, 2}) <
      etaMaxStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) := by
    rw [heta0, top_fin3_etaMaxStable_zero_two, hmean01, hmean21, hvar01, hvar21]
    simp only [rtt, show s((0 : Fin 3), 1) ≠ s(2, 1) by simp, ↓reduceIte, Nat.cast_one,
      Nat.cast_ofNat]
    have hsq : Real.sqrt (1 / 4 + 99 / 100) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h02adm : IsAdmissibleCut (0 : Fin 3) 1 {0, 2} :=
    (isAdmissibleCut_iff _ _ _).mpr ⟨by simp, by simp⟩
  exact ⟨G, inferInstance, p, rtt, fun e _ ↦ by dsimp [p]; split_ifs <;> norm_num,
    fun e _ ↦ by dsimp [rtt]; split_ifs <;> omega, top_fin3_strict_of_gap (by linarith),
    (etaMax_le_etaMaxStable G (linkMeanBase p) (linkVar p rtt) rtt h02adm).trans_lt heta02⟩

/-- **Counterexample (`etaMin < etaMinStable` under strict stability)**: on
`⊤ : SimpleGraph (Fin 3)` with valid Bernoulli parameters, `{0}` is strictly stable yet
`etaMin < etaMinStable`. -/
theorem stable_etaMin_lt_etaMinStable_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (_ : Fintype G.edgeSet) (p : Sym2 (Fin 3) → ℝ)
      (rtt : Sym2 (Fin 3) → ℕ),
      (∀ e ∈ G.edgeSet, 0 ≤ p e ∧ p e ≤ 1) ∧ (∀ e ∈ G.edgeSet, 0 < rtt e) ∧
      IsStrictlyMinCutStable G 0 1
        (normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1)
        (normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1) (cutEdges G {0}) ∧
      TauCeti.TerminalCut.pairMinimumValue
          (fun S ↦ etaMinStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G S)) 0 1 <
        etaMinStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let p : Sym2 (Fin 3) → ℝ := fun e ↦
    if e = s(0, 1) then 1 / 2 else if e = s(0, 2) then 1 else 9999 / 10000
  let rtt : Sym2 (Fin 3) → ℕ := fun e ↦ if e = s(0, 2) then 100 else 1
  have hmaxRtt : maxRtt G rtt = 100 :=
    top_fin3_maxRtt_eq (e₀ := s(0, 2)) (fun e _ ↦ by dsimp [rtt]; split_ifs <;> omega)
      (by rw [top_fin3_edgeFinset]; simp) (by simp [rtt])
  have hmean01 : normMeanRate G (linkMeanBase p) rtt s(0, 1) = 50 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]; norm_num
  have hmean02 : normMeanRate G (linkMeanBase p) rtt s(0, 2) = 0 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]
  have hmean21 : normMeanRate G (linkMeanBase p) rtt s(2, 1) = 1 / 100 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]; norm_num
  have hvar01 : linkVar p rtt s(0, 1) = 1 / 4 := by simp [linkVar_def, p, rtt]; norm_num
  have hvar02 : linkVar p rtt s(0, 2) = 0 := by simp [linkVar_def, p, rtt]
  have hvar21 : linkVar p rtt s(2, 1) = 9999 / 100000000 := by
    simp [linkVar_def, p, rtt]; norm_num
  have hmax02 : normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(0, 2) = 0 := by
    simp [normMaxRate_def, hmean02, hvar02]
  have hmin21 : 0 < normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(2, 1) := by
    simp only [normMinRate_def, hmean21, hvar21, rtt, show s((2 : Fin 3), 1) ≠ s(0, 2) by simp,
      ↓reduceIte, Nat.cast_one, div_one, one_mul]
    have hsq : Real.sqrt (9999 / 100000000) < 1 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsqrt_half : Real.sqrt (1 / 4 + 0) = 1 / 2 := by
    rw [add_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have heta0 :
      etaMinStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) = 50 - 1 / 202 := by
    rw [top_fin3_etaMinStable_zero, hmean01, hmean02, hvar01, hvar02, hsqrt_half]
    simp only [rtt, show s((0 : Fin 3), 1) ≠ s(0, 2) by simp, ↓reduceIte, Nat.cast_one,
      Nat.cast_ofNat]
    norm_num
  have heta02 : etaMinStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0, 2}) <
      etaMinStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) := by
    rw [heta0, top_fin3_etaMinStable_zero_two, hmean01, hmean21, hvar01, hvar21]
    simp only [rtt, show s((0 : Fin 3), 1) ≠ s(0, 2) by simp,
      show s((2 : Fin 3), 1) ≠ s(0, 2) by simp, ↓reduceIte, Nat.cast_one]
    have hsq : 1 / 2 ≤ Real.sqrt (1 / 4 + 9999 / 100000000) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv :
        (1 / 2 : ℝ) / ((1 : ℝ) + 1) ≤ Real.sqrt (1 / 4 + 9999 / 100000000) / ((1 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hsq (by norm_num)
    linarith
  have h02adm : IsAdmissibleCut (0 : Fin 3) 1 {0, 2} :=
    (isAdmissibleCut_iff _ _ _).mpr ⟨by simp, by simp⟩
  exact ⟨G, inferInstance, p, rtt, fun e _ ↦ by dsimp [p]; split_ifs <;> norm_num,
    fun e _ ↦ by dsimp [rtt]; split_ifs <;> omega, top_fin3_strict_of_gap (by linarith),
    (etaMin_le_etaMinStable G (linkMeanBase p) (linkVar p rtt) rtt h02adm).trans_lt heta02⟩

/-- **Counterexample (`∑ normMaxRate` vs `etaMaxStable`)**: even when `C₀` (`|C₀| = 2`) is
strictly min-cut stable over `[normMinRate 1, normMaxRate 1]`, a valid box realization can
strictly exceed `etaMaxStable ... C₀` (and another fall strictly below `etaMinStable ... C₀`). -/
theorem stable_realized_cut_outside_etaStable_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (_ : Fintype G.edgeSet) (p : Sym2 (Fin 3) → ℝ)
      (rtt : Sym2 (Fin 3) → ℕ) (rHi rLo : Sym2 (Fin 3) → ℝ),
      IsStrictlyMinCutStable G 0 1
        (normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1)
        (normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1) (cutEdges G {0}) ∧
      IsValidRealization G
        (normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1)
        (normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1) rHi ∧
      IsValidRealization G
        (normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1)
        (normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1) rLo ∧
      etaMaxStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) <
        TauCeti.pairCutCapacity rHi {0} ∧
      TauCeti.pairCutCapacity rLo {0} <
        etaMinStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let p : Sym2 (Fin 3) → ℝ := fun e ↦ if e = s(2, 1) then 0 else 1 / 2
  let rtt : Sym2 (Fin 3) → ℕ := fun _ ↦ 4
  let rHi := edgeSupported G (normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1)
  let rLo := edgeSupported G (normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1)
  have hmaxRtt : maxRtt G rtt = 4 :=
    top_fin3_maxRtt_eq (e₀ := s(0, 1)) (fun _ _ ↦ le_rfl)
      (by rw [top_fin3_edgeFinset]; simp) rfl
  have hmean01 : normMeanRate G (linkMeanBase p) rtt s(0, 1) = 1 / 2 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]; norm_num
  have hmean02 : normMeanRate G (linkMeanBase p) rtt s(0, 2) = 1 / 2 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]; norm_num
  have hvar01 : linkVar p rtt s(0, 1) = 1 := by simp [linkVar_def, p, rtt]; norm_num
  have hvar02 : linkVar p rtt s(0, 2) = 1 := by simp [linkVar_def, p, rtt]; norm_num
  have hmax01 : normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(0, 1) = 3 / 4 := by
    simp [normMaxRate_def, hmean01, hvar01, rtt]; norm_num
  have hmax02 : normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(0, 2) = 3 / 4 := by
    simp [normMaxRate_def, hmean02, hvar02, rtt]; norm_num
  have hmin01 : normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(0, 1) = 1 / 4 := by
    simp [normMinRate_def, hmean01, hvar01, rtt]; norm_num
  have hmin02 : normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(0, 2) = 1 / 4 := by
    simp [normMinRate_def, hmean02, hvar02, rtt]; norm_num
  have hmin21 : normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(2, 1) = 1 := by
    simp [normMinRate_def, normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt,
      linkVar_def, p, rtt]
  have hle_all : ∀ e ∈ G.edgeSet,
      normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 e ≤
        normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1 e :=
    fun e _ ↦ normMinRate_le_normMaxRate G zero_le_one e
  have hrHi_cap : TauCeti.pairCutCapacity rHi {0} = 3 / 2 := by
    rw [pairCutCapacity_edgeSupported_eq_sum, top_fin3_cutEdges_zero,
      Finset.sum_pair (by simp), hmax01, hmax02]; norm_num
  have hrLo_cap : TauCeti.pairCutCapacity rLo {0} = 1 / 2 := by
    rw [pairCutCapacity_edgeSupported_eq_sum, top_fin3_cutEdges_zero,
      Finset.sum_pair (by simp), hmin01, hmin02]; norm_num
  have hdiv : Real.sqrt (1 + 1) / (4 + 4) < 2 / (4 + 4) :=
    div_lt_div_of_pos_right (by rw [Real.sqrt_lt' (by norm_num)]; norm_num) (by norm_num)
  have hetaMax :
      etaMaxStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) < 3 / 2 := by
    rw [top_fin3_etaMaxStable_zero, hmean01, hmean02, hvar01, hvar02]
    simp only [rtt, Nat.cast_ofNat]; linarith
  have hetaMin :
      1 / 2 < etaMinStable G (linkMeanBase p) (linkVar p rtt) rtt (cutEdges G {0}) := by
    rw [top_fin3_etaMinStable_zero, hmean01, hmean02, hvar01, hvar02]
    simp only [rtt, Nat.cast_ofNat]; linarith
  exact ⟨G, inferInstance, p, rtt, rHi, rLo, top_fin3_strict_of_gap (by linarith),
    isValidRealization_edgeSupported fun e he ↦ ⟨hle_all e he, le_rfl⟩,
    isValidRealization_edgeSupported fun e he ↦ ⟨le_rfl, hle_all e he⟩,
    hrHi_cap ▸ hetaMax, hrLo_cap ▸ hetaMin⟩

end StableThroughputBounds

section GeneralStabilityAndCounterexamples

variable {V : Type*}

/-- Adversarial edge-rate assignment relative to cut `S₀`: assigns `hi e` on `e ∈ cutEdges G S₀`,
`lo e` on other edges of `G`, and `0` off `G.edgeSet`. -/
noncomputable def adversarialRate (G : SimpleGraph V) [Fintype G.edgeSet]
    (lo hi : Sym2 V → ℝ) (S₀ : Finset V) (e : Sym2 V) : ℝ :=
  let := Classical.dec (e ∈ G.edgeSet)
  let := Classical.dec (e ∈ cutEdges G S₀)
  if e ∈ G.edgeSet then (if e ∈ cutEdges G S₀ then hi e else lo e) else 0

@[simp]
theorem adversarialRate_apply_of_mem_cutEdges (G : SimpleGraph V) [Fintype G.edgeSet]
    (lo hi : Sym2 V → ℝ) {S₀ : Finset V} {e : Sym2 V} (he : e ∈ cutEdges G S₀) :
    adversarialRate G lo hi S₀ e = hi e := by
  classical
  have hedge : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (cutEdges_subset_edgeFinset S₀ he)
  simp [adversarialRate, hedge, he]

@[simp]
theorem adversarialRate_apply_of_not_mem_cutEdges (G : SimpleGraph V) [Fintype G.edgeSet]
    (lo hi : Sym2 V → ℝ) {S₀ : Finset V} {e : Sym2 V} (hedge : e ∈ G.edgeSet)
    (he : e ∉ cutEdges G S₀) : adversarialRate G lo hi S₀ e = lo e := by
  classical
  simp [adversarialRate, hedge, he]

@[simp]
theorem adversarialRate_apply_of_not_mem_edgeSet (G : SimpleGraph V) [Fintype G.edgeSet]
    (lo hi : Sym2 V → ℝ) (S₀ : Finset V) {e : Sym2 V} (hedge : e ∉ G.edgeSet) :
    adversarialRate G lo hi S₀ e = 0 := by
  classical
  simp [adversarialRate, hedge]

theorem adversarialRate_isValidRealization (G : SimpleGraph V) [Fintype G.edgeSet]
    {lo hi : Sym2 V → ℝ} (hle : ∀ e ∈ G.edgeSet, lo e ≤ hi e) (S₀ : Finset V) :
    IsValidRealization G lo hi (adversarialRate G lo hi S₀) := by
  rw [isValidRealization_iff]
  refine ⟨fun e he ↦ adversarialRate_apply_of_not_mem_edgeSet G lo hi S₀ he, fun e he ↦ ?_⟩
  by_cases hcut : e ∈ cutEdges G S₀
  · rw [adversarialRate_apply_of_mem_cutEdges G lo hi hcut]; exact ⟨hle e he, le_rfl⟩
  · rw [adversarialRate_apply_of_not_mem_cutEdges G lo hi he hcut]; exact ⟨le_rfl, hle e he⟩

/-- **Exact general-graph characterization of minimum-cut stability**: for an admissible cut
`S₀` and valid intervals `lo ≤ hi`, `cutEdges G S₀` is stable across all valid realizations
if and only if `S₀` is a minimum cut under the single worst-case assignment
`adversarialRate G lo hi S₀`. -/
theorem adversarial_minCut_characterization [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {s d : V} {lo hi : Sym2 V → ℝ} {S₀ : Finset V}
    (hS₀ : IsAdmissibleCut s d S₀) (hle : ∀ e ∈ G.edgeSet, lo e ≤ hi e) :
    IsMinCutStable G s d lo hi (cutEdges G S₀) ↔
      IsMinCut G s d (adversarialRate G lo hi S₀) S₀ := by
  classical
  constructor
  · intro hstab
    obtain ⟨S, hSmin, hSeq⟩ := hstab _ (adversarialRate_isValidRealization G hle S₀)
    rw [isMinCut_iff_sum] at hSmin ⊢; exact ⟨hS₀, fun T hT ↦ hSeq ▸ hSmin.2 T hT⟩
  · intro hadv r hr
    have hr' := (isValidRealization_iff G lo hi r).mp hr
    refine ⟨S₀, ?_, rfl⟩
    rw [isMinCut_iff_sum] at hadv ⊢
    refine ⟨hS₀, fun T hT ↦ ?_⟩
    have hadv_le := hadv.2 T hT
    have hdiff_S0 : ∑ e ∈ cutEdges G S₀ \ cutEdges G T, r e ≤
        ∑ e ∈ cutEdges G S₀ \ cutEdges G T, adversarialRate G lo hi S₀ e :=
      Finset.sum_le_sum fun e he ↦ by
        have heS := (Finset.mem_sdiff.mp he).1
        rw [adversarialRate_apply_of_mem_cutEdges G lo hi heS]
        exact (hr'.2 e (SimpleGraph.mem_edgeFinset.mp (cutEdges_subset_edgeFinset S₀ heS))).2
    have hdiff_T : ∑ e ∈ cutEdges G T \ cutEdges G S₀, adversarialRate G lo hi S₀ e ≤
        ∑ e ∈ cutEdges G T \ cutEdges G S₀, r e :=
      Finset.sum_le_sum fun e he ↦ by
        have hedge := SimpleGraph.mem_edgeFinset.mp
          (cutEdges_subset_edgeFinset T (Finset.mem_sdiff.mp he).1)
        rw [adversarialRate_apply_of_not_mem_cutEdges G lo hi hedge (Finset.mem_sdiff.mp he).2]
        exact (hr'.2 e hedge).1
    have hsplit : ∀ (A B : Finset (Sym2 V)) (f : Sym2 V → ℝ),
        ∑ e ∈ A, f e = ∑ e ∈ A \ B, f e + ∑ e ∈ A ∩ B, f e := fun A B f ↦ by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (s := A) (t := B)),
        Finset.sdiff_union_inter]
    rw [hsplit (cutEdges G S₀) (cutEdges G T), hsplit (cutEdges G T) (cutEdges G S₀),
      Finset.inter_comm] at hadv_le ⊢
    linarith

lemma exists_mem_edges_crosses_of_walk {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (w : G.Walk u v), u ∈ S → v ∉ S →
      ∃ e ∈ w.edges, e ∈ G.edgeSet ∧ e.Crosses S
  | _, _, .nil, hu, hv => False.elim (hv hu)
  | u, _, @SimpleGraph.Walk.cons _ _ _ x v hadj p, hu, hv => by
    by_cases hx : x ∈ S
    · obtain ⟨e, hep, hedge, hcr⟩ := exists_mem_edges_crosses_of_walk p hx hv
      exact ⟨e, by simp [SimpleGraph.Walk.edges_cons, hep], hedge, hcr⟩
    · refine ⟨s(u, x), by simp [SimpleGraph.Walk.edges_cons], ?_,
        Sym2.crosses_mk_iff.mpr (Or.inl ⟨hu, hx⟩)⟩
      rw [SimpleGraph.mem_edgeSet]; exact hadj

/-- **Edge-disjoint path sufficiency**: on a family of pairwise edge-disjoint $s$–$d$ paths `P i`
covering `cutEdges G S₀` with one cut edge `e₀ i` per path, if `0 ≤ lo` on all edges and
`hi (e₀ i) ≤ lo e` for every other edge `e` on `P i`, then `cutEdges G S₀` is stable. -/
theorem disjointPaths_bottleNeck_stable [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {s d : V} {lo hi : Sym2 V → ℝ} {S₀ : Finset V}
    (hS₀ : IsAdmissibleCut s d S₀) {ι : Type*} [Fintype ι] (P : ι → G.Path s d)
    (hdisj : Pairwise fun i j ↦ ∀ e, e ∈ (P i).1.edges → e ∉ (P j).1.edges)
    (e₀ : ι → Sym2 V) (he₀_path : ∀ i, e₀ i ∈ (P i).1.edges)
    (he₀_cut : ∀ i, e₀ i ∈ cutEdges G S₀) (hcov : cutEdges G S₀ ⊆ Finset.univ.image e₀)
    (hlo_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ lo e)
    (hbottle : ∀ i, ∀ e ∈ (P i).1.edges, e ≠ e₀ i → hi (e₀ i) ≤ lo e) :
    IsMinCutStable G s d lo hi (cutEdges G S₀) := by
  classical
  have he₀_inj : Function.Injective e₀ := fun i j hij ↦ by
    by_contra hne; exact hdisj hne (e₀ i) (he₀_path i) (hij ▸ he₀_path j)
  have hcut_eq : cutEdges G S₀ = Finset.univ.image e₀ := le_antisymm hcov fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact he₀_cut i
  intro r hr
  have hr' := (isValidRealization_iff G lo hi r).mp hr
  refine ⟨S₀, ?_, rfl⟩; rw [isMinCut_iff_sum]; refine ⟨hS₀, fun T hT ↦ ?_⟩
  have hT_adm := (isAdmissibleCut_iff s d T).mp hT
  have hf_ex : ∀ i : ι, ∃ e, e ∈ (P i).1.edges ∧ e ∈ cutEdges G T := fun i ↦ by
    obtain ⟨e, hep, hedge, hcr⟩ := exists_mem_edges_crosses_of_walk (P i).1 hT_adm.1 hT_adm.2
    exact ⟨e, hep, mem_cutEdges_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hedge, hcr⟩⟩
  choose f hf_path hf_cut using hf_ex
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; exact hdisj hne (f i) (hf_path i) (hij ▸ hf_path j)
  have hf_sub : Finset.univ.image f ⊆ cutEdges G T := fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact hf_cut i
  have hf_sum_le : ∑ i : ι, r (f i) ≤ ∑ e ∈ cutEdges G T, r e := by
    rw [← Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun e he _ ↦ ?_
    have hedge := SimpleGraph.mem_edgeFinset.mp (cutEdges_subset_edgeFinset T he)
    exact (hlo_nonneg e hedge).trans (hr'.2 e hedge).1
  have hpt : ∀ i : ι, r (e₀ i) ≤ r (f i) := fun i ↦ by
    by_cases heq : f i = e₀ i
    · rw [heq]
    · have he₀_edge := SimpleGraph.mem_edgeFinset.mp (cutEdges_subset_edgeFinset S₀ (he₀_cut i))
      have hf_edge := SimpleGraph.mem_edgeFinset.mp (cutEdges_subset_edgeFinset T (hf_cut i))
      linarith [(hr'.2 (e₀ i) he₀_edge).2, hbottle i (f i) (hf_path i) heq,
        (hr'.2 (f i) hf_edge).1]
  rw [hcut_eq, Finset.sum_image (fun a _ b _ h ↦ he₀_inj h)]
  exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans hf_sum_le

/-- **Algorithm `verifyStabilityCheck` (Section V-B, L312–318)**: computable pairwise check of
`hi e_i ≤ lo e_j` across every cut edge `e_i ∈ C₀` and every edge `e_j ∈ E` flagged by
`samePath e_i e_j`. -/
def verifyStabilityCheck {V K : Type*} [DecidableEq V] [LE K]
    [DecidableRel (fun a b : K ↦ a ≤ b)] (E C₀ : Finset (Sym2 V))
    (samePath : Sym2 V → Sym2 V → Bool) (lo hi : Sym2 V → K) : Bool :=
  decide (∀ e_i ∈ C₀, ∀ e_j ∈ E, samePath e_i e_j = true → e_i ≠ e_j → hi e_i ≤ lo e_j)

theorem verifyStabilityCheck_eq_true_iff {V K : Type*} [DecidableEq V] [LE K]
    [DecidableRel (fun a b : K ↦ a ≤ b)] (E C₀ : Finset (Sym2 V))
    (samePath : Sym2 V → Sym2 V → Bool) (lo hi : Sym2 V → K) :
    verifyStabilityCheck E C₀ samePath lo hi = true ↔
      ∀ e_i ∈ C₀, ∀ e_j ∈ E, samePath e_i e_j = true → e_i ≠ e_j → hi e_i ≤ lo e_j :=
  iff_of_eq decide_eq_true_eq

/-- Exact edge-pair comparison count `|C₀| * |E|` performed by `verifyStabilityCheck`. -/
def verifyStabilityCheckSteps {V : Type*} (E C₀ : Finset (Sym2 V)) : ℕ := C₀.card * E.card

theorem verifyStabilityCheckSteps_def {V : Type*} (E C₀ : Finset (Sym2 V)) :
    verifyStabilityCheckSteps E C₀ = C₀.card * E.card := by rfl

/-- `O(|E|^2)` comparison-count bound for `verifyStabilityCheck` when `C₀ ⊆ G.edgeFinset`. -/
theorem verifyStabilityCheckSteps_le_sq {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {C₀ : Finset (Sym2 V)} (hC : C₀ ⊆ G.edgeFinset) :
    verifyStabilityCheckSteps G.edgeFinset C₀ ≤ G.edgeFinset.card ^ 2 := by
  rw [verifyStabilityCheckSteps_def, sq]; exact Nat.mul_le_mul_right _ (Finset.card_le_card hC)

/-- Correctness of `verifyStabilityCheck` on edge-disjoint path networks: when `samePath`
returns `true` on every pair of edges sharing a path `P i`, passing `verifyStabilityCheck`
implies `IsMinCutStable`. -/
theorem verifyStabilityCheck_implies_stable_of_disjointPaths [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {s d : V} {lo hi : Sym2 V → ℝ} {S₀ : Finset V}
    (hS₀ : IsAdmissibleCut s d S₀) {ι : Type*} [Fintype ι] (P : ι → G.Path s d)
    (hdisj : Pairwise fun i j ↦ ∀ e, e ∈ (P i).1.edges → e ∉ (P j).1.edges)
    (e₀ : ι → Sym2 V) (he₀_path : ∀ i, e₀ i ∈ (P i).1.edges)
    (he₀_cut : ∀ i, e₀ i ∈ cutEdges G S₀) (hcov : cutEdges G S₀ ⊆ Finset.univ.image e₀)
    (hlo_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ lo e) (samePath : Sym2 V → Sym2 V → Bool)
    (hsame : ∀ i, ∀ e ∈ (P i).1.edges, samePath (e₀ i) e = true)
    (hcheck : let := Classical.decRel (fun a b : ℝ ↦ a ≤ b)
      verifyStabilityCheck G.edgeFinset (cutEdges G S₀) samePath lo hi = true) :
    IsMinCutStable G s d lo hi (cutEdges G S₀) := by
  classical
  have hcond : ∀ e_i ∈ cutEdges G S₀, ∀ e_j ∈ G.edgeFinset,
      samePath e_i e_j = true → e_i ≠ e_j → hi e_i ≤ lo e_j := by
    simpa [verifyStabilityCheck_eq_true_iff] using hcheck
  exact disjointPaths_bottleNeck_stable G hS₀ P hdisj e₀ he₀_path he₀_cut hcov hlo_nonneg
    fun i e hep hne ↦ hcond (e₀ i) (he₀_cut i) e
      (SimpleGraph.mem_edgeFinset.mpr ((P i).1.edges_subset_edgeSet hep)) (hsame i e hep) hne.symm

/-- Four-vertex Wheatstone topology on `Fin 4` (`s = 0`, `u = 1`, `v = 2`, `d = 3`, edges
`s(0,1), s(0,2), s(1,2), s(1,3), s(2,3)`, missing only `s(0,3)`). -/
def wheatstoneGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 3)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem wheatstoneGraph_adj (u v : Fin 4) :
    wheatstoneGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 3) := Iff.rfl

instance instDecidableRelWheatstoneGraphAdj : DecidableRel wheatstoneGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (wheatstoneGraph_adj u v).symm

private lemma wheatstoneGraph_edgeFinset :
    wheatstoneGraph.edgeFinset = {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3)} := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, wheatstoneGraph_adj]
    fin_cases u <;> fin_cases v <;> simp

private lemma wheatstoneGraph_admissible_cases {S : Finset (Fin 4)}
    (hS : IsAdmissibleCut (0 : Fin 4) 3 S) :
    S = {0} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2} := by
  rw [isAdmissibleCut_iff] at hS
  by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S
  · right; right; right; ext x; fin_cases x <;> simp [hS.1, hS.2, h1, h2]
  · right; left; ext x; fin_cases x <;> simp [hS.1, hS.2, h1, h2]
  · right; right; left; ext x; fin_cases x <;> simp [hS.1, hS.2, h1, h2]
  · left; ext x; fin_cases x <;> simp [hS.1, hS.2, h1, h2]

private lemma wheatstone_cutEdges_0 : cutEdges wheatstoneGraph {0} = {s(0, 1), s(0, 2)} := by
  ext e; rw [mem_cutEdges_iff, wheatstoneGraph_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

private lemma wheatstone_cutEdges_01 :
    cutEdges wheatstoneGraph {0, 1} = {s(0, 2), s(1, 2), s(1, 3)} := by
  ext e; rw [mem_cutEdges_iff, wheatstoneGraph_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

private lemma wheatstone_cutEdges_02 :
    cutEdges wheatstoneGraph {0, 2} = {s(0, 1), s(1, 2), s(2, 3)} := by
  ext e; rw [mem_cutEdges_iff, wheatstoneGraph_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

private lemma wheatstone_cutEdges_012 :
    cutEdges wheatstoneGraph {0, 1, 2} = {s(1, 3), s(2, 3)} := by
  ext e; rw [mem_cutEdges_iff, wheatstoneGraph_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

private lemma wheatstone_sum_0 (r : Sym2 (Fin 4) → ℝ) :
    ∑ e ∈ cutEdges wheatstoneGraph {0}, r e = r s(0, 1) + r s(0, 2) := by
  rw [wheatstone_cutEdges_0, Finset.sum_pair (by simp)]

private lemma wheatstone_sum_01 (r : Sym2 (Fin 4) → ℝ) :
    ∑ e ∈ cutEdges wheatstoneGraph {0, 1}, r e = r s(0, 2) + (r s(1, 2) + r s(1, 3)) := by
  rw [wheatstone_cutEdges_01, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]

private lemma wheatstone_sum_02 (r : Sym2 (Fin 4) → ℝ) :
    ∑ e ∈ cutEdges wheatstoneGraph {0, 2}, r e = r s(0, 1) + (r s(1, 2) + r s(2, 3)) := by
  rw [wheatstone_cutEdges_02, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]

private lemma wheatstone_sum_012 (r : Sym2 (Fin 4) → ℝ) :
    ∑ e ∈ cutEdges wheatstoneGraph {0, 1, 2}, r e = r s(1, 3) + r s(2, 3) := by
  rw [wheatstone_cutEdges_012, Finset.sum_pair (by simp)]

private lemma wheatstone_edge_bounds {lo hi : Sym2 (Fin 4) → ℝ} {r : Sym2 (Fin 4) → ℝ}
    (hr : IsValidRealization wheatstoneGraph lo hi r) (e : Sym2 (Fin 4))
    (he : e ∈ ({s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4)))) :
    lo e ≤ r e ∧ r e ≤ hi e :=
  ((isValidRealization_iff _ _ _ _).mp hr).2 e
    (by rw [← SimpleGraph.mem_edgeFinset, wheatstoneGraph_edgeFinset]; exact he)

/-- **Counterexample 1 (L304 / L312 erratum: stability does not imply path bottleneck)**:
on `wheatstoneGraph` (`s = 0`, `d = 3`) with intervals `s(0,1) ∈ [1,2]`, `s(0,2) ∈ [5,6]`,
`s(1,3) ∈ [10,11]`, `s(2,3) ∈ [10,11]`, `s(1,2) ∈ [0,10]`, cut `S₀ = {0}` is strictly
min-cut stable (capacity `≤ 8 < 11`), yet on the simple `0`–`3` path `0 - 1 - 2 - 3`, every cut
edge `e_i ∈ cutEdges wheatstoneGraph {0}` fails `hi e_i ≤ lo s(1,2)`. -/
theorem stability_not_implies_path_bottleneck :
    ∃ (lo hi : Sym2 (Fin 4) → ℝ),
      (∀ e ∈ wheatstoneGraph.edgeSet, 0 ≤ lo e ∧ lo e ≤ hi e) ∧
      IsStrictlyMinCutStable wheatstoneGraph 0 3 lo hi (cutEdges wheatstoneGraph {0}) ∧
      ∃ (p : wheatstoneGraph.Path 0 3),
        ∀ e_i ∈ cutEdges wheatstoneGraph {0}, e_i ∈ p.1.edges →
          ∃ e_j ∈ p.1.edges, e_j ≠ e_i ∧ hi e_i > lo e_j := by
  let lo : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) then 1 else if e = s(0, 2) then 5 else if e = s(1, 2) then 0 else 10
  let hi : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) then 2 else if e = s(0, 2) then 6 else if e = s(1, 2) then 10 else 11
  have hstrict : IsStrictlyMinCutStable wheatstoneGraph 0 3 lo hi
      (cutEdges wheatstoneGraph {0}) := by
    have h0adm : IsAdmissibleCut (0 : Fin 4) 3 {0} :=
      (isAdmissibleCut_iff _ _ _).mpr ⟨Finset.mem_singleton_self _, by simp⟩
    have hlt_other : ∀ r, IsValidRealization wheatstoneGraph lo hi r →
        ∀ T, IsAdmissibleCut (0 : Fin 4) 3 T → T ≠ {0} →
          ∑ e ∈ cutEdges wheatstoneGraph {0}, r e < ∑ e ∈ cutEdges wheatstoneGraph T, r e := by
      intro r hr T hT hTne
      have hr01 := wheatstone_edge_bounds hr s(0, 1) (by simp)
      have hr02 := wheatstone_edge_bounds hr s(0, 2) (by simp)
      have hr12 := wheatstone_edge_bounds hr s(1, 2) (by simp)
      have hr13 := wheatstone_edge_bounds hr s(1, 3) (by simp)
      have hr23 := wheatstone_edge_bounds hr s(2, 3) (by simp)
      dsimp [lo, hi] at hr01 hr02 hr12 hr13 hr23; rw [wheatstone_sum_0]
      rcases wheatstoneGraph_admissible_cases hT with rfl | rfl | rfl | rfl
      · exact False.elim (hTne rfl)
      · rw [wheatstone_sum_01]; linarith
      · rw [wheatstone_sum_02]; linarith
      · rw [wheatstone_sum_012]; linarith
    refine ⟨fun r hr ↦ ⟨{0}, ?_, rfl⟩, fun r S hr hS ↦ ?_⟩
    · rw [isMinCut_iff_sum]; refine ⟨h0adm, fun T hT ↦ ?_⟩
      by_cases hT0 : T = {0}; · rw [hT0]
      · exact (hlt_other r hr T hT hT0).le
    · rw [isMinCut_iff_sum] at hS
      by_cases hS0 : S = {0}; · rw [hS0]
      · exact False.elim ((hlt_other r hr S hS.1 hS0).not_ge (hS.2 {0} h0adm))
  have hadj01 : wheatstoneGraph.Adj 0 1 := (wheatstoneGraph_adj 0 1).mpr ⟨by decide, by simp⟩
  have hadj12 : wheatstoneGraph.Adj 1 2 := (wheatstoneGraph_adj 1 2).mpr ⟨by decide, by simp⟩
  have hadj23 : wheatstoneGraph.Adj 2 3 := (wheatstoneGraph_adj 2 3).mpr ⟨by decide, by simp⟩
  let w : wheatstoneGraph.Walk 0 3 := .cons hadj01 (.cons hadj12 (.cons hadj23 .nil))
  refine ⟨lo, hi, fun e _ ↦ by dsimp [lo, hi]; split_ifs <;> norm_num, hstrict,
    ⟨w, SimpleGraph.Walk.IsPath.mk' (by simp [w])⟩, fun e_i he_cut _ ↦ ?_⟩
  rw [wheatstone_cutEdges_0] at he_cut
  refine ⟨s(1, 2), by simp [w, SimpleGraph.Walk.edges_cons], ?_, ?_⟩
  · rcases Finset.mem_insert.mp he_cut with rfl | hmem <;>
      [skip; rw [Finset.mem_singleton.mp hmem]] <;> simp
  · rcases Finset.mem_insert.mp he_cut with rfl | hmem <;>
      [skip; rw [Finset.mem_singleton.mp hmem]] <;> (dsimp [lo, hi]; norm_num)

private lemma wheatstone_walk_nil {u : Fin 4} {w : wheatstoneGraph.Walk u u} (hw : w.IsPath) :
    w = .nil := by
  cases w with
  | nil => rfl
  | cons _ w' => have hnd := hw.support_nodup; simp [SimpleGraph.Walk.end_mem_support] at hnd

private lemma wheatstone_tail_not_mem {u v w : Fin 4} {hadj : wheatstoneGraph.Adj u v}
    {p : wheatstoneGraph.Walk v w} (hp : (SimpleGraph.Walk.cons hadj p).IsPath) : u ∉ p.support :=
  (List.nodup_cons.mp (by simpa using hp.support_nodup)).1

private lemma wheatstone_paths_0_3 (p : wheatstoneGraph.Path 0 3) :
    p.1.edges = [s(0, 1), s(1, 3)] ∨ p.1.edges = [s(0, 2), s(2, 3)] ∨
    p.1.edges = [s(0, 1), s(1, 2), s(2, 3)] ∨ p.1.edges = [s(0, 2), s(2, 1), s(1, 3)] := by
  have hp : p.1.IsPath := p.2
  cases h1 : p.1 with
  | @cons _ v _ hadj1 w1 =>
    have hp1 : (SimpleGraph.Walk.cons hadj1 w1).IsPath := h1 ▸ hp
    have h0w1 := wheatstone_tail_not_mem hp1
    have hv : v = 1 ∨ v = 2 := by rw [wheatstoneGraph_adj] at hadj1; fin_cases v <;> simp_all
    rcases hv with rfl | rfl <;> cases h2 : w1 with
    | @cons _ u _ hadj2 w2 =>
      have hp2 : (SimpleGraph.Walk.cons hadj2 w2).IsPath := h2 ▸ hp1.of_cons
      have hw2 := wheatstone_tail_not_mem hp2
      have h0u : (0 : Fin 4) ≠ u := fun h0 ↦ h0w1 (by simp [h2, h0])
      rw [wheatstoneGraph_adj] at hadj2
      first
      | (have hu : u = 2 ∨ u = 3 := by fin_cases u <;> simp_all
         rcases hu with rfl | rfl
         · cases h3 : w2 with
           | @cons _ z _ hadj3 w3 =>
             have hp3 : (SimpleGraph.Walk.cons hadj3 w3).IsPath := h3 ▸ hp2.of_cons
             have hz : z = 3 := by
               have h0z : (0 : Fin 4) ≠ z := fun h0 ↦ h0w1 (by simp [h2, h3, h0])
               have h1z : (1 : Fin 4) ≠ z := fun h1' ↦ hw2 (by simp [h3, h1'])
               rw [wheatstoneGraph_adj] at hadj3; fin_cases z <;> simp_all
             subst hz; rw [wheatstone_walk_nil hp3.of_cons]; right; right; left; simp
         · rw [wheatstone_walk_nil hp2.of_cons]; left; simp)
      | (have hu : u = 1 ∨ u = 3 := by fin_cases u <;> simp_all
         rcases hu with rfl | rfl
         · cases h3 : w2 with
           | @cons _ z _ hadj3 w3 =>
             have hp3 : (SimpleGraph.Walk.cons hadj3 w3).IsPath := h3 ▸ hp2.of_cons
             have hz : z = 3 := by
               have h0z : (0 : Fin 4) ≠ z := fun h0 ↦ h0w1 (by simp [h2, h3, h0])
               have h2z : (2 : Fin 4) ≠ z := fun h2' ↦ hw2 (by simp [h3, h2'])
               rw [wheatstoneGraph_adj] at hadj3; fin_cases z <;> simp_all
             subst hz; rw [wheatstone_walk_nil hp3.of_cons]; right; right; right; simp
         · rw [wheatstone_walk_nil hp2.of_cons]; right; left; simp)

/-- **Counterexample 2 (L304 / L312 erratum: path bottleneck does not imply stability)**:
on `wheatstoneGraph` (`s = 0`, `d = 3`) with intervals `s(0,1), s(2,3) ∈ [12, 13]`,
`s(0,2), s(1,3) ∈ [10, 11]`, and `s(1,2) ∈ [5, 6]`, every simple `0`–`3` path contains a cut
edge `e_i ∈ cutEdges wheatstoneGraph {0, 1}` satisfying `hi e_i ≤ lo e_j` for all other edges
`e_j` on that path, yet `cutEdges wheatstoneGraph {0, 1}` has capacity `≥ 25 > 24 ≥ cap({0})`
and is never realized by any minimum cut under any valid realization. -/
theorem path_bottleneck_not_implies_stability :
    ∃ (lo hi : Sym2 (Fin 4) → ℝ),
      (∀ e ∈ wheatstoneGraph.edgeSet, 0 ≤ lo e ∧ lo e ≤ hi e) ∧
      IsAdmissibleCut (0 : Fin 4) 3 {0, 1} ∧
      (∀ p : wheatstoneGraph.Path 0 3,
        ∃ e_i ∈ cutEdges wheatstoneGraph {0, 1},
          e_i ∈ p.1.edges ∧ ∀ e_j ∈ p.1.edges, e_j ≠ e_i → hi e_i ≤ lo e_j) ∧
      ¬ IsMinCutStable wheatstoneGraph 0 3 lo hi (cutEdges wheatstoneGraph {0, 1}) ∧
      ∀ r S, IsValidRealization wheatstoneGraph lo hi r →
        IsMinCut wheatstoneGraph 0 3 r S →
        cutEdges wheatstoneGraph S ≠ cutEdges wheatstoneGraph {0, 1} := by
  let lo : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) ∨ e = s(2, 3) then 12 else if e = s(1, 2) then 5 else 10
  let hi : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) ∨ e = s(2, 3) then 13 else if e = s(1, 2) then 6 else 11
  have hbounds : ∀ e ∈ wheatstoneGraph.edgeSet, 0 ≤ lo e ∧ lo e ≤ hi e := fun e _ ↦ by
    dsimp [lo, hi]; split_ifs <;> norm_num
  have hadm : IsAdmissibleCut (0 : Fin 4) 3 {0, 1} :=
    (isAdmissibleCut_iff _ _ _).mpr ⟨by simp, by simp⟩
  have hpath : ∀ p : wheatstoneGraph.Path 0 3,
      ∃ e_i ∈ cutEdges wheatstoneGraph {0, 1},
        e_i ∈ p.1.edges ∧ ∀ e_j ∈ p.1.edges, e_j ≠ e_i → hi e_i ≤ lo e_j := fun p ↦ by
    rcases wheatstone_paths_0_3 p with h | h | h | h
    · refine ⟨s(1, 3), by rw [wheatstone_cutEdges_01]; simp, by simp [h], fun e_j he hne ↦ ?_⟩
      simp only [h, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> [skip; exact False.elim (hne rfl)]; dsimp [lo, hi]; norm_num
    · refine ⟨s(0, 2), by rw [wheatstone_cutEdges_01]; simp, by simp [h], fun e_j he hne ↦ ?_⟩
      simp only [h, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> [exact False.elim (hne rfl); skip]; dsimp [lo, hi]; norm_num
    · refine ⟨s(1, 2), by rw [wheatstone_cutEdges_01]; simp, by simp [h], fun e_j he hne ↦ ?_⟩
      simp only [h, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        first | exact False.elim (hne rfl) | (dsimp [lo, hi]; norm_num)
    · refine ⟨s(1, 2), by rw [wheatstone_cutEdges_01]; simp, by simp [h, Sym2.eq_swap],
        fun e_j he hne ↦ ?_⟩
      simp only [h, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | hsw | rfl <;>
        first | exact False.elim (hne (hsw.trans Sym2.eq_swap)) | (dsimp [lo, hi]; norm_num)
  have hnever : ∀ r S, IsValidRealization wheatstoneGraph lo hi r →
      IsMinCut wheatstoneGraph 0 3 r S →
      cutEdges wheatstoneGraph S ≠ cutEdges wheatstoneGraph {0, 1} := fun r S hr hS hEq ↦ by
    have hr01 := wheatstone_edge_bounds hr s(0, 1) (by simp)
    have hr02 := wheatstone_edge_bounds hr s(0, 2) (by simp)
    have hr12 := wheatstone_edge_bounds hr s(1, 2) (by simp)
    have hr13 := wheatstone_edge_bounds hr s(1, 3) (by simp)
    dsimp [lo, hi] at hr01 hr02 hr12 hr13
    have h0adm : IsAdmissibleCut (0 : Fin 4) 3 {0} :=
      (isAdmissibleCut_iff _ _ _).mpr ⟨Finset.mem_singleton_self _, by simp⟩
    have hle := ((isMinCut_iff_sum _ _ _ _ _).mp hS).2 {0} h0adm
    rw [hEq, wheatstone_sum_01, wheatstone_sum_0] at hle; linarith
  have hnot : ¬ IsMinCutStable wheatstoneGraph 0 3 lo hi (cutEdges wheatstoneGraph {0, 1}) :=
    fun hstab ↦ by
      let r0 := adversarialRate wheatstoneGraph lo hi {0, 1}
      have hr0 := adversarialRate_isValidRealization wheatstoneGraph
        (fun e he ↦ (hbounds e he).2) {0, 1}
      obtain ⟨S, hSmin, hSeq⟩ := hstab r0 hr0; exact hnever r0 S hr0 hSmin hSeq
  exact ⟨lo, hi, hbounds, hadm, hpath, hnot, hnever⟩

end GeneralStabilityAndCounterexamples

end Papers.arxiv_2507_14852
